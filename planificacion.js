/* ============================================================================
   PLANIFICACIÓN (V53) y SUBPLANO DIARIO (V54) — módulo aparte de index.html
   Usa de la app: S, $, el, esc, fnum, parseNum, uid, today, fday, toast, ask, actMenu, dbBatch, dbAll,
   dbByPlan, allMarks, openPlan, setMod, setMode, inPoly, simplify, planLabel, ancestors, fName…
   La app lo llama solo a través de window.PL (al final del archivo).

   DATOS (almacén «pln», un registro por elemento; k = clase):
     cfg  ajustes: categorías y colores de estado (uno solo, id «cfg»). Su calendario es el de los planos sin obra:
          el de cada obra, y qué empresas trabajan en ella, van en su carpeta (cal, emps)
     emp  empresa o subcontrata        uni  unidad de planificación = grupo de zonas
     ord  orden de trabajo: z[] = partida por zona {p plano, r zona, q cantidad, h horas, est}
     dia  una cuadrilla, un día: n×h asignado y rn×rh real EN EL MISMO registro (no se duplica);
          zs[] = zonas en las que ha estado {p,r,h}. h = horas de esa zona, solo si se reparten a mano
     rut  hoja de ruta: par[] = paradas en orden; pts[] = recorrido dibujado
   ZONAS: son las «zonas del plano» de siempre (plano.regions, coordenadas 0–1) con más datos; pl=1 si nació aquí.
   SEGUIMIENTO: cada marca puede llevar ot (orden), ote (empresa) y otq (reparto de los ml por zona).
   ============================================================================ */
(()=>{'use strict';
const VER=78,clone=o=>JSON.parse(JSON.stringify(o)),nz=v=>v==null||v===''?null:v;
let R=new Map(),MK=[],UN=new Map(),UM=new Map(),mkDirty=true;   // registros de planificación · marcas de Seguimiento con orden
const recs=k=>[...R.values()].filter(r=>r.k===k);

/* ---------- Catálogos ---------- */
const CATS0=[['Tuberías','TUB','#2563eb'],['Conductos','CON','#16a34a'],['Válvulas y equipos','VAL','#9333ea'],['Soportación','SOP','#64748b'],['Aislamiento','AIS','#ca8a04'],['Regulación','REG','#0891b2'],['Compuertas cortafuego','CCF','#dc2626'],['Elementos de difusión','DIF','#0d9488'],['Control y electricidad','CTR','#db2777'],['Otras actividades','OTR','#6b7280']]
  .map(([n,cod,c],i)=>({id:'c'+(i+1),n,cod,c}));
// cuatro estados. «Anulada» no se elige: se pone con su botón, para no contar una orden sin tener que borrarla
const EST={pla:['Pendiente','#2563eb'],eje:['En marcha','#d97706'],blo:['Parada','#dc2626'],hec:['Terminada','#16a34a'],can:['Anulada','#475569']};
const EST0={bor:'pla',lis:'pla',par:'eje'};   // estados de versiones anteriores
const ZE={pen:['Pendiente','#94a3b8'],eje:['En marcha','#d97706'],blo:['Parada','#dc2626'],hec:['Terminada','#16a34a']};
const ZF={'':'Sin definir',nol:'No liberada',lib:'Liberada',ent:'Entregada'};
const PRIO={1:'Alta',2:'Normal',3:'Baja'};
// las mismas causas para bloquear una orden y para las horas perdidas de un parte: así se pueden sumar
const MOT=['Falta de personal','Material no entregado por el proveedor','Material sin localizar o dañado en almacén','Zona no liberada','Interferencia con otro industrial','Planos pendientes','Falta de medios auxiliares','Sin tajo: esperando a que acabe otra orden','Otras causas'];
const motL=v=>[['','Elige…'],...uniq([...MOT,v]).map(b=>[b,b])],uniq=L=>[...new Set(L.filter(Boolean))];
const TIPOS=['Habitación','Pasillo','Administración','Sala de espera','Central','Cuarto técnico','Patinillo','Cubierta','Zona exterior'];
const UDP=['ml','m²','ud','kg','h'];
const cfg=()=>{const c=R.get('cfg')||{};return {id:'cfg',k:'cfg',...c,cats:c.cats||CATS0,cal:{dias:[1,2,3,4,5],h:8,fest:[],...c.cal},col:c.col||{}};};
const eC=k=>cfg().col[k]||EST[k]?.[1]||'#94a3b8',cat=id=>cfg().cats.find(c=>c.id===id)||{id:'',n:'(sin categoría)',cod:'—',c:'#6b7280'};
const emp=id=>R.get(id)?.k==='emp'?R.get(id):null,eNm=id=>id?emp(id)?.n||'(empresa borrada)':'Sin asignar';
const nf=v=>v==null?'':String(v).replace('.',','),q2=v=>Math.round(v*100)/100,sum=a=>a.reduce((x,y)=>x+y,0);
const qt=(v,u)=>v==null?'—':fnum(v)+(u?' '+esc(u):''),ht=v=>v==null?'—':fnum(v,v%1?1:0)+' h';
const bad=t=>`<span style="background:${esc(t[1])}" class="est">${esc(t[0])}</span>`,estB=k=>bad([EST[k]?.[0]||k,eC(k)]);

/* ---------- Fechas y calendario laboral (AAAA-MM-DD) ---------- */
const D=s=>new Date(s+'T12:00'),iso=d=>d.getFullYear()+'-'+String(d.getMonth()+1).padStart(2,'0')+'-'+String(d.getDate()).padStart(2,'0');
const addD=(s,n)=>{const d=D(s);d.setDate(d.getDate()+n);return iso(d);},diff=(a,b)=>Math.round((D(b)-D(a))/864e5);
// obra en la que se está; calC(obra) = su calendario; calO(orden) = el de la obra de esa orden
const obHoy=()=>S.plan?obraOf(S.plan.id):ancestors(S.homeF).pop()?.id||'';
const calC=(ob=obHoy())=>({...cfg().cal,...(fById(ob)?.cal||{})}),calO=o=>calC(planOf(o?.planId)?obraOf(o.planId):undefined);
const isWD=(s,c=calC())=>c.dias.includes(D(s).getDay())&&!c.fest.includes(s);
const nextWD=(s,c=calC())=>{for(let i=0;i<400&&!isWD(s,c);i++)s=addD(s,1);return s;};
// fin = último día laborable; media jornada ocupa un día entero en el calendario
const finOf=(ini,dur,c=calC())=>{if(!ini||!(dur>0))return '';let s=nextWD(ini,c);for(let n=Math.ceil(dur)-1,i=0;n>0&&i<4000;i++){s=addD(s,1);if(isWD(s,c))n--;}return s;};
const wdays=(a,b,c=calC())=>{let n=0;if(a&&b)for(let s=a,i=0;s<=b&&i<4000;s=addD(s,1),i++)if(isWD(s,c))n++;return n;};
const feMal=s=>!!s&&!(s>='2000-01-01'&&s<='2100-12-31'),feTx=s=>`El año de la fecha ${fday(s)} no es correcto.`;   // «0026» al teclear el año
const lunes=s=>addD(s,-((D(s).getDay()+6)%7)),fc=s=>s?s.slice(8)+'/'+s.slice(5,7):'—';
const dw=s=>D(s).toLocaleDateString('es-ES',{weekday:'short'}).replace('.','');

/* ---------- Zonas ---------- */
const planOf=id=>S.plan?.id===id?S.plan:S.plans.find(p=>p.id===id);
const obraOf=pid=>{const p=planOf(pid),a=p?ancestors(p.folderId):[];return a.length?a[a.length-1].id:'';};
const zReg=z=>z&&(planOf(z.p)?.regions||[]).find(r=>r.id===z.r),zk=z=>z?z.p+'|'+z.r:'';
const rNm=r=>(r.cod?r.cod+' · ':'')+r.name,zNm=z=>{if(!z)return 'Toda la orden';const r=zReg(z);return r?rNm(r):(z.nm||'zona')+' (borrada)';};
const zPl=z=>zReg(z)?.planta||'';
const obraPlans=()=>{const o=S.plan?obraOf(S.plan.id):null;return S.plans.filter(p=>o==null||obraOf(p.id)===o);};
// de la obra abierta (o de un plano ya borrado: no se esconde nada)
// una orden y un parte (o ruta) de la misma obra: los códigos OT-001… se repiten entre obras
const mismaOb=(o,pid=S.plan?.id)=>!planOf(o.planId)||!planOf(pid)||obraOf(o.planId)===obraOf(pid);
const enObra=x=>!S.plan||!planOf(x.planId)||obraOf(x.planId)===obraOf(S.plan.id);
const zList=ps=>ps.flatMap(p=>(planOf(p.id)?.regions||[]).map(r=>({p:p.id,r:r.id,g:r})));
const bbox=P=>{const x=P.map(p=>p.x),y=P.map(p=>p.y);return [Math.min(...x),Math.min(...y),Math.max(...x),Math.max(...y)];};
// punto interior para rótulos y paradas (el centro de gravedad puede caer fuera en zonas con forma de L)
function inner(P){let A=0,X=0,Y=0;P.forEach((a,i)=>{const b=P[(i+1)%P.length],k=a.x*b.y-b.x*a.y;A+=k;X+=(a.x+b.x)*k;Y+=(a.y+b.y)*k;});
  const c=Math.abs(A)>1e-12?{x:X/3/A,y:Y/3/A}:P[0];if(inPoly(P,c.x,c.y))return c;const xs=[];
  for(let i=0;i<P.length;i++){const a=P[i],b=P[(i+1)%P.length];if((a.y>c.y)!==(b.y>c.y))xs.push((b.x-a.x)*(c.y-a.y)/(b.y-a.y)+a.x);}
  xs.sort((a,b)=>a-b);let best=null;for(let i=0;i+1<xs.length;i+=2)if(!best||xs[i+1]-xs[i]>best[1]-best[0])best=[xs[i],xs[i+1]];
  return best?{x:(best[0]+best[1])/2,y:c.y}:c;}
const hitZ=(p,pg=S.page)=>{const L=(S.plan?.regions||[]).filter(r=>r.page===pg&&r.polys.some(P=>inPoly(P,p.x,p.y)));const ar=r=>sum(r.polys.map(polyAreaPt));return L.sort((a,b)=>ar(a)-ar(b))[0]||null;};
async function savePlan(p,ops=[]){await dbBatch([{s:'plans',v:p},...ops]);const i=S.plans.findIndex(x=>x.id===p.id);if(i>=0&&S.plans[i]!==p)S.plans[i]={...S.plans[i],regions:p.regions};}

/* ---------- Cálculos de una orden: previsto · asignado · real ---------- */
const asgT=(o,a)=>{const i=a.ini||o.ini,f=a.fin||o.fin;return a.n>0&&a.h>0&&i&&f?a.n*a.h*wdays(i,f,calO(o)):null;};
const hPrev=o=>{if(o.hp!=null)return o.hp;const L=(o.asg||[]).map(a=>asgT(o,a)).filter(v=>v!=null);return L.length?q2(sum(L)):null;};
// horas previstas de cada zona: las puestas a mano y, el resto de la orden, repartido según la cantidad de cada zona. Si falta alguna cantidad no se inventa
const hzDe=o=>{const M=new Map(),A=[],H=hPrev(o);let r=H;for(const z of o.z||[])if(z.h!=null){M.set(zk(z),z.h);r-=z.h;}else A.push(z);if(H==null||!A.length||r<=.05)return M;
  if(A.length===1)M.set(zk(A[0]),q2(r));else if(A.every(z=>z.q>0)){const q=sum(A.map(z=>z.q));let k=r;A.forEach((z,i)=>{const v=i<A.length-1?q2(r*z.q/q):q2(k);k-=v;M.set(zk(z),v);});}return M;};
// lo que suman a mano, si no casa con la orden
const hzMal=o=>{const H=hPrev(o),m=(o.z||[]).filter(z=>z.h!=null);if(H==null||!m.length)return null;const s=q2(sum(m.map(z=>z.h)));return m.length<o.z.length?(s>H-.05?s:null):Math.abs(s-H)>.05?s:null;};
const qPrev=o=>{const L=(o.z||[]).map(z=>z.q).filter(v=>v!=null);return L.length?q2(sum(L)):null;};
const diasOf=o=>recs('dia').filter(d=>d.o===o.id),hA=d=>d.n>0&&d.h>0?d.n*d.h:null,hR=d=>d.rn!=null&&d.rh!=null?d.rn*d.rh:null;
// zonas de un parte. Los de la V53 traen una sola en z; con varias, las horas solo se reparten si lo dice quien lo apunta
const zsOf=d=>d.zs?.length?d.zs:d.z?[{...d.z,h:null}]:[];
const hDe=(d,z)=>{const L=zsOf(d);return L.length===1?hR(d):z.h??null;};
const zsNm=(d,n=3)=>{const L=zsOf(d);return L.length>n?`${L.slice(0,n).map(zNm).join(', ')} y ${L.length-n} más`:L.map(zNm).join(', ');};
const MQ={ml:'plano',ud:'cont','m²':'chapa'};
const porPlano=o=>o.ud==='ml'&&o.mq!=='parte'||o.ud==='ud'&&o.mq==='cont'||o.ud==='m²'&&o.mq==='chapa';   // de dónde sale lo ejecutado: UNA sola fuente por orden
// zona de la orden donde está un equipo: por su sitio en el plano; si queda fuera de todas las zonas, la que tenga puesta su marca
const zU=(L,p,pg,x,y,nm)=>{const D=L.filter(z=>z.p===p&&zReg(z)?.page===pg),i=D.find(z=>zReg(z).polys.some(P=>inPoly(P,x,y)));if(i||!nm||(planOf(p)?.regions||[]).some(r=>r.page===pg&&r.polys.some(P=>inPoly(P,x,y))))return i;return D.find(z=>zReg(z).name===nm);};
function real(o){const z=new Map(),g=k=>{if(!z.has(k))z.set(k,{q:null,h:null});return z.get(k);},ad=(k,f,v)=>{const c=g(k);c[f]=(c[f]||0)+v;};
  const r={q:null,h:null,a:null,sin:0,otra:0,n:0,z};
  for(const d of diasOf(o)){const a=hA(d),h=hR(d);if(a!=null)r.a=(r.a||0)+a;if(h!=null){r.h=(r.h||0)+h;let k=h;for(const z of zsOf(d)){const v=hDe(d,z);if(v!=null){ad(zk(z),'h',v);k-=v;}}if(k>.005)ad('','h',q2(k));}
    if(d.q!=null){if(porPlano(o))r.otra+=d.q;else{r.q=(r.q||0)+d.q;ad(zsOf(d).length===1?zk(zsOf(d)[0]):'','q',d.q);}}}
  for(const m of MK)if(m.ot===o.id){r.n++;if(!m.hl||m.est!=='res')continue;
    // equipos: las unidades contadas en Medición que ha pintado este avance
    if(o.ud==='ud'&&porPlano(o)){const L=UN.get(m.id);if(!L){r.sin++;continue;}for(const u of L){const z=zU(o.z,u.p,u.pg,u.x,u.y,u.z);r.q=(r.q||0)+1;ad(z?zk(z):'','q',1);}continue;}
    // conducto: los m² de lo medido en Medición que ha pintado este avance
    if(o.ud==='m²'){const L=UM.get(m.id);if(!porPlano(o)){r.otra+=sum((L||[]).map(u=>u.q));continue;}if(!L){r.sin++;continue;}for(const u of L){const z=zU(o.z,u.p,u.pg,u.x,u.y,u.z);r.q=(r.q||0)+u.q;ad(z?zk(z):'','q',u.q);}continue;}
    if(!porPlano(o)){r.otra+=m.medido||0;continue;}if(m.medido==null){r.sin++;continue;}
    r.q=(r.q||0)+m.medido;for(const x of m.otq||[{r:'',q:m.medido}])ad(x.r?m.planId+'|'+x.r:'',"q",x.q);}
  for(const k of ['q','h','a'])if(r[k]!=null)r[k]=q2(r[k]);return r;}
const pct=(a,b)=>a!=null&&b>0?pcAv(a,b):null;
const vivo=o=>!['hec','can'].includes(o.est);
const estZ=k=>ZE[k]||ZE.pen;
// lo que falta en una zona para llegar a lo previsto: {q hecho, f falta}, o null si está completa o no se puede saber
// lo que sobra en las zonas de al lado se descuenta: es el tramo que cruza el límite
function falta(o,z,mas=0){if(z.q==null)return null;const t=real(o);if(t.q==null&&!mas)return null;const hz=y=>t.z.get(zk(y))?.q||0,q=q2(hz(z)+mas),so=(t.z.get('')?.q||0)+sum(o.z.filter(y=>zk(y)!==zk(z)).map(y=>Math.max(0,hz(y)-(y.q||0)))),f=q2(z.q-q-so);return f>(o.ud==='ud'?.5:Math.max(.5,z.q*.02))?{q,f}:null;}
// zonas sin cerrar que ya tienen toda su cantidad ejecutada
const complZ=o=>real(o).q==null?[]:o.z.filter(z=>!['hec','blo'].includes(z.est)&&z.q>0&&(real(o).z.get(zk(z))?.q||0)>0&&!falta(o,z));
const faltaTx=(o,z,x)=>`${zNm(z)}: ${nf(x.q)} de ${nf(z.q)} ${o.ud} (faltan ${nf(x.f)} ${o.ud})`;
// el estado de la orden sigue al de sus zonas; «Parada» y «Anulada» solo se cambian a mano
function autoEst(o){if(['blo','can'].includes(o.est)||!o.z.length)return;const h=o.z.filter(z=>z.est==='hec').length;
  if(h===o.z.length){o.est='hec';o.rfin=o.rfin||maxReal(o)||today();}else{if(o.est==='hec')o.rfin='';if(h||o.z.some(z=>z.est==='eje'))o.est='eje';else if(o.est==='hec')o.est=o.rini?'eje':'pla';}}
const maxReal=o=>[...diasOf(o).filter(d=>hR(d)!=null||d.q!=null).map(d=>d.f),...MK.filter(m=>m.ot===o.id&&m.hl).map(m=>iso(new Date(m.created)))].sort().pop()||'';
const TRK={cod:'Código',cat:'Categoría',des:'Descripción',ini:'Inicio previsto',dur:'Duración (días)',fin:'Fin previsto',est:'Estado',prio:'Prioridad',enc:'Encargado',hp:'Horas previstas a mano',ud:'Unidad',rini:'Inicio real',rfin:'Fin real'};
function hist(o,old){if(!old)return;const c=[],v=(k,x)=>x==null||x===''?'—':k==='est'?EST[x]?.[0]||x:k==='cat'?cat(x).n:k==='prio'?PRIO[x]:/^(ini|fin|rini|rfin)$/.test(k)?fday(x):String(x);
  for(const k in TRK)if((nz(old[k])??'')!==(nz(o[k])??''))c.push([TRK[k],v(k,old[k]),v(k,o[k])]);
  const as=x=>(x.asg||[]).map(a=>`${eNm(a.e)} ${nf(a.n)||'?'}×${nf(a.h)||'?'} h${a.ini||a.fin?` ${fc(a.ini||x.ini)}–${fc(a.fin||x.fin)}`:''}`).join(' + ')||'—',zs=x=>(x.z||[]).map(z=>zNm(z)+(z.q!=null?` ${nf(z.q)} ${x.ud||''}`:'')+(z.h!=null?` (${ht(z.h)} a mano)`:'')).join(', ')||'—',dp=x=>(x.dep||[]).map(i=>R.get(i)?.cod||'?').join(', ')||'—';
  for(const [t,f] of [['Recursos',as],['Zonas y cantidades',zs],['Dependencias',dp],['Materiales',x=>(x.mat||[]).map(m=>`${m.des}: ${m.rec?`recibido ${fday(m.rec)}${m.qr!=null?` (${nf(m.qr)} ${m.ud||''})`:''}`:m.prev?`previsto ${fday(m.prev)}`:'sin fecha'}`).join(', ')||'—']])if(f(old)!==f(o))c.push([t,f(old),f(o)]);
  if(old.b0&&!o.b0)c.push(['Plazo inicial',`${fday(old.b0.ini)}–${fday(old.b0.fin)}`,'el actual']);
  if(c.length)o.hist=[...(old.hist||[]),{t:Date.now(),c}].slice(-60);}
// el primer plazo que se dio se guarda una sola vez: sin él, al mover la orden desaparecería el retraso
const plazo0=(o,old)=>{if(old&&!o.b0&&!old.b0&&dates(old)&&(old.ini!==o.ini||old.fin!==o.fin))o.b0={ini:old.ini,fin:old.fin};};
const lab0=(a,b,c=calC())=>!a||!b||a===b?0:b>a?wdays(addD(a,1),b,c):-wdays(addD(b,1),a,c);   // días laborables de a hasta b
// retraso frente al primer plazo; una orden viva que ya ha pasado su fecha cuenta hasta hoy
const retr=o=>!dates(o)||o.est==='can'?null:lab0((o.b0||o).fin,o.est==='hec'?o.rfin||o.fin:o.fin<today()?today():o.fin,calO(o));
/* Materiales de la orden: mat[] = {des,prov,q,ud,ped fecha de pedido,prev entrega prevista,rec recibido,qr cantidad válida recibida,ubi dónde está,obs} */
const matOk=m=>!!m.rec&&(m.q==null||m.qr!=null&&m.qr>=m.q);
const matE=m=>matOk(m)?m.ubi?['En obra','#16a34a']:['En obra, sin ubicación','#0891b2']:m.rec?m.qr==null?['Recibido sin contar','#d97706']:['Incompleto','#dc2626']:m.prev&&m.prev<today()?['Retrasado','#dc2626']:m.ped?m.prev?['Pedido','#2563eb']:['Pedido sin fecha','#d97706']:['Sin pedir','#94a3b8'];
const matF=o=>(o.mat||[]).filter(m=>!matOk(m)),matQ=m=>m.q==null?'—':m.rec?`${m.qr==null?'?':fnum(m.qr)} de ${fnum(m.q)} ${esc(m.ud||'')}`:`${fnum(m.q)} ${esc(m.ud||'')}`;
async function saveOrd(o,extra=[]){const old=R.get(o.id);hist(o,old);plazo0(o,old);const zs=x=>(x?.z||[]).map(zk).sort().join();if(old&&zs(old)!==zs(o))extra=[...extra,...await reparte([o])];o.updated=Date.now();o.planId=o.z[0]?.p||o.planId||S.plan?.id;await dbBatch([{s:'pln',v:o},...extra]);await marcasAlDia(extra);}
const put=async(...L)=>dbBatch(L.map(v=>({s:'pln',v})));
function nextCod(){const o=S.plan?obraOf(S.plan.id):null,n=Math.max(0,...recs('ord').filter(x=>o==null||obraOf(x.planId)===o).map(x=>+(/(\d+)$/.exec(x.cod)||[])[1]||0));return 'OT-'+String(n+1).padStart(3,'0');}
const newOrd=(zs=[])=>({id:uid(),k:'ord',planId:zs[0]?.p||S.plan?.id,cod:nextCod(),cat:localStorage.getItem('plCat')||'c1',des:'',z:zs.map(z=>({p:z.p,r:z.r,nm:zNm(z),q:null,h:null,est:'pen'})),ini:'',dur:null,fin:'',prio:2,est:'pla',enc:'',hp:null,ud:'ml',mq:'plano',obs:'',dep:[],asg:[],lk:[],mat:[],bq:null,rini:'',rfin:'',hist:[],created:Date.now()});

/* ---------- Avisos: dependencias, solapes, sobrecarga ---------- */
const dates=o=>!!(o.ini&&o.fin),cross=(a,b)=>dates(a)&&dates(b)&&a.ini<=b.fin&&b.ini<=a.fin;
// la misma zona, aunque esté en otro plano de la obra (conductos y tuberías): por código; si no, por nombre y planta (o la misma carpeta)
const misma=(a,b)=>{if(zk(a)===zk(b))return true;if(a.p===b.p)return false;const x=zReg(a),y=zReg(b);if(!x||!y||obraOf(a.p)!==obraOf(b.p))return false;if(x.cod&&y.cod)return fold(x.cod)===fold(y.cod);
  const pa=fold(x.planta||''),pb=fold(y.planta||'');return fold(x.name)===fold(y.name)&&(pa||pb?pa===pb:!!planOf(a.p).folderId&&planOf(a.p).folderId===planOf(b.p).folderId);};
function avisos(L){const W=[],ids=new Set(L.map(o=>o.id)),A=recs('ord').filter(o=>vivo(o)&&dates(o));
  for(const o of L){if(!vivo(o))continue;
    for(const i of o.dep||[]){const p=R.get(i);if(p&&p.est!=='can'&&dates(o)&&(p.rfin||p.fin)&&o.ini<=(p.rfin||p.fin))W.push({o:o.id,t:'dep',m:`<b>${esc(o.cod)}</b> empieza el ${fday(o.ini)} y depende de <b>${esc(p.cod)}</b>, que acaba el ${fday(p.rfin||p.fin)}.`});}
    if(o.fin&&o.fin<today())W.push({o:o.id,t:'ret',m:`<b>${esc(o.cod)}</b> tenía que acabar el ${fday(o.fin)} y ${o.z.length&&complZ(o).length===o.z.filter(z=>z.est!=='hec').length?'ya está todo ejecutado: falta darla por terminada (Ejecutar › ✓ Zonas)':`sigue ${EST[o.est][0].toLowerCase()}`}.`});
    if(o.ini&&!isWD(o.ini,calO(o)))W.push({o:o.id,t:'fes',m:`<b>${esc(o.cod)}</b> empieza en día no laborable (${fday(o.ini)}): cuenta desde el ${fday(nextWD(o.ini,calO(o)))}.`});}
  const H0=today(),H1=(s=>{for(let i=0;i<5;i++)s=nextWD(addD(s,1));return s;})(H0);
  // material: lo que no va a estar cuando empieza la orden
  for(const o of L)if(vivo(o))for(const m of matF(o)){const c=`<b>${esc(o.cod)}</b>: ${esc(m.des)}${m.prov?` (${esc(m.prov)})`:''}`,p=(t,x='mat')=>W.push({o:o.id,t:x,m:`${c} ${t}`}),ya=o.est!=='pla';
    if(m.rec)p(m.qr==null?'está recibido pero nadie ha contado lo que ha llegado.':`ha llegado incompleto o con piezas no válidas: ${matQ(m)}.`);
    else if(m.prev&&m.prev<H0)p(`tenía que llegar el ${fday(m.prev)} y no consta recibido.`);
    else if(m.prev&&o.ini&&m.prev>=o.ini)p(`llega el ${fday(m.prev)} y la orden ${ya?'ya ha empezado':`empieza el ${fday(o.ini)}`}.`);
    else if(!m.prev&&o.ini&&o.ini<=addD(H0,30))p(m.ped?`está pedido sin fecha de entrega y la orden empieza el ${fday(o.ini)}.`:`no está pedido y la orden empieza el ${fday(o.ini)}.`);}
  for(const o of L)if(vivo(o)&&o.ini&&o.ini<=H1&&!o.rini)for(const m of o.mat||[])if(matOk(m)&&!m.ubi)W.push({o:o.id,t:'mat',m:`<b>${esc(o.cod)}</b>: ${esc(m.des)} está en obra, pero no se ha apuntado dónde.`});
  // terminadas a las que les falta cantidad: o queda trabajo, o lo previsto estaba mal
  for(const o of L)if(o.est!=='can'){const F=o.z.filter(z=>z.est==='hec').map(z=>[z,falta(o,z)]).filter(x=>x[1]);if(F.length)W.push({o:o.id,t:'fal',m:`<b>${esc(o.cod)}</b> está dada por terminada y le falta cantidad en ${esc(F.map(([z,x])=>faltaTx(o,z,x)).join('; '))}. O queda trabajo, o la cantidad prevista no es la buena.`});}
  for(const o of L)if(vivo(o)&&mCam.get(o.id)?.length)W.push({o:o.id,t:'med',m:`<b>${esc(o.cod)}</b>: la medición ha cambiado desde que se trajo (${esc(mqTx(o))}). Abre la orden y pulsa «Traer de Medición».`});
  // paradas: que no se queden olvidadas
  for(const o of L)if(o.est==='blo')W.push({o:o.id,t:'blo',m:`<b>${esc(o.cod)}</b> está parada: ${esc((o.bq?.mot||'sin motivo').toLowerCase())}${o.bq?.obs?` (${esc(o.bq.obs)})`:''}.`});
  // la misma actividad y zona, a dos empresas
  A.forEach((a,i)=>A.slice(i+1).forEach(b=>{if(a.cat!==b.cat||fold(a.des)!==fold(b.des)||!(ids.has(a.id)||ids.has(b.id)))return;const ea=uniq((a.asg||[]).map(x=>x.e)),eb=uniq((b.asg||[]).map(x=>x.e));if(!ea.length||!eb.length||ea.some(e=>eb.includes(e)))return;
    const c=a.z.filter(z=>b.z.some(y=>misma(z,y)));if(c.length)W.push({o:a.id,t:'dos',m:`<b>${esc(a.cod)}</b> (${esc(ea.map(eNm).join(', '))}) y <b>${esc(b.cod)}</b> (${esc(eb.map(eNm).join(', '))}) son el mismo trabajo en ${esc(c.map(zNm).join(', '))}: dos empresas para lo mismo.`});}));
  // empresas que ya están en obra y se quedan paradas entre un trabajo y otro, en las próximas dos semanas
  for(const e of recs('emp')){const O=A.filter(o=>dates(o)&&(o.asg||[]).some(a=>a.e===e.id));if(!O.some(o=>ids.has(o.id))||!recs('dia').some(d=>d.e===e.id&&hR(d)!=null))continue;const ult=O.map(o=>o.ini).sort().pop(),T=[];
    for(let s=nextWD(H0),k=0;k<10&&s<ult;k++,s=nextWD(addD(s,1)))if(!O.some(o=>o.est!=='blo'&&(o.ini<=s&&s<=o.fin||s===H0&&o.fin<s)))T.push(s);
    if(T.length)W.push({o:O.find(o=>o.ini>T[0])?.id||O[0].id,t:'par',m:`<b>${esc(e.n)}</b> no tiene trabajo previsto ${T.length===1?`el ${fday(T[0])}`:`${T.length} días, desde el ${fday(T[0])}`}${(c=>c?` (${nf(c)} operarios inscritos)`:'')(inscr(e.id,obraOf(L[0].planId)))}.`});}
  A.forEach((a,i)=>A.slice(i+1).forEach(b=>{if(!(ids.has(a.id)||ids.has(b.id))||!cross(a,b))return;const c=a.z.filter(z=>b.z.some(y=>misma(z,y)));
    if(c.length)W.push({o:a.id,t:'zon',m:`<b>${esc(a.cod)}</b> (${esc(cat(a.cat).n)}) y <b>${esc(b.cod)}</b> (${esc(cat(b.cat).n)}) coinciden en ${esc(c.map(zNm).join(', '))} del ${fday(a.ini>b.ini?a.ini:b.ini)} al ${fday(a.fin<b.fin?a.fin:b.fin)}.`});}));
  // personal: lo que piden las órdenes de la obra contra los operarios que la empresa tiene inscritos en ella
  for(const ob of uniq(L.map(o=>obraOf(o.planId))))for(const e of recs('emp')){const cap=inscr(e.id,ob),T={},H=calC(ob).h||8;if(!cap)continue;
    for(const o of A)if(obraOf(o.planId)===ob)for(const a of o.asg||[]){if(a.e!==e.id||!(a.n>0&&a.h>0))continue;const i=a.ini||o.ini,f=a.fin||o.fin,c=calO(o);if(i&&f)for(let s=i,k=0;s<=f&&k<400;s=addD(s,1),k++)if(isWD(s,c)){const x=T[s]??={h:0,n:0,o:new Set()};x.h+=a.n*a.h;x.n+=a.n;x.o.add(o);}}
    const B=Object.keys(T).filter(s=>T[s].h>cap*H+.01&&[...T[s].o].some(o=>ids.has(o.id))).sort();if(!B.length)continue;
    const x=T[B.reduce((x,y)=>T[y].h>T[x].h?y:x)],Q=[...x.o];
    W.push({o:Q.find(o=>ids.has(o.id))?.id||Q[0].id,e:e.id,t:'per',m:`<b>${esc(e.n)}</b>: ${Q.map(o=>`<b>${esc(o.cod)}</b>`).join(' y ')} ${Q.length>1?'suman':'pide'} ${nf(x.n)} operarios (${ht(q2(x.h))} al día) y en esta obra hay ${nf(cap)} inscritos (${ht(q2(cap*H))} al día). Pasa en ${B.length} día(s) desde el ${fday(B[0])}. Baja los de la orden o, si hay más inscritos, corrige la ficha.`});}
  // asistencia: los que vienen de verdad, según los últimos partes, contra los que prevé la orden
  for(const o of L)if(vivo(o)&&o.est!=='blo'&&dates(o))for(const e of uniq((o.asg||[]).filter(a=>a.e&&a.n>0&&a.h>0).map(a=>a.e))){const as=asist(o,e);if(!as||as.v>=as.n*.9)continue;const q=queda(o,H0);
    W.push({o:o.id,t:'asi',m:`<b>${esc(eNm(e))}</b> en <b>${esc(o.cod)}</b>: la orden cuenta con ${nf(as.n)} operarios y vienen ${fnum(as.v,1)} de media (últimos ${as.d} días con parte, a jornada completa).${!q.rit?'':q.f>o.fin?` A este ritmo acaba el ${fday(q.f)}, no el ${fday(o.fin)}: usa «Reprogramar».`:' Aun así, llega a la fecha prevista.'}`});}
  // horas por zona escritas a mano que no casan con las de la orden
  for(const o of L)if(vivo(o)){const x=hzMal(o);if(x!=null)W.push({o:o.id,t:'hzo',m:`<b>${esc(o.cod)}</b>: las horas puestas a mano en sus zonas suman ${ht(x)} y la orden tiene ${ht(hPrev(o))}. En la orden › Más datos › Horas, borra la casilla de la zona para que se calcule sola.`});}
  // lo que hay que resolver, primero; compartir zona suele ser normal y va al final
  const P={fal:-1,med:-.5,mat:0,blo:1,dep:2,per:3,asi:3.5,dos:4,ret:5,par:6,hzo:6.5,fes:7,zon:8};return W.sort((a,b)=>P[a.t]-P[b.t]);}
const avTit=W=>{const n=W.filter(w=>w.t==='zon').length,m=W.length-n;return [m&&`${m} por resolver (material, cantidades, dependencias, personal o retrasos)`,n&&`${n} coincidencia(s) de trabajos en la misma zona`].filter(Boolean).join(' · ');};

// media de operarios de una empresa en una orden, en jornadas completas, en sus últimos 5 días con parte
function asist(o,e){const D={};for(const d of diasOf(o))if(d.e===e&&hR(d)!=null)D[d.f]=(D[d.f]||0)+hR(d);const K=Object.keys(D).sort().slice(-5),u=K[K.length-1],P=(o.asg||[]).filter(a=>a.e===e&&a.n>0&&a.h>0),Q=P.filter(a=>(a.ini||'')<=u&&u<=(a.fin||'9')),V=Q.length?Q:P;
  if(K.length<2||!V.length)return null;const n=sum(V.map(a=>a.n)),h=sum(V.map(a=>a.n*a.h))/n;return {n,d:K.length,v:sum(K.map(k=>D[k]))/K.length/h};}
// lo que queda de una orden empezada: por lo ejecutado; si no hay nada pintado, por las horas. Con un solo día de parte aún no hay ritmo (rit)
function queda(o,hoy=today()){const w0=nextWD(hoy),t=real(o),q=qPrev(o),h=hPrev(o),dw=new Set(diasOf(o).filter(d=>hR(d)>0).map(d=>d.f)).size,dur=o.dur||wdays(o.ini,o.fin)||1,rq=dw>1&&t.q>0&&q>0,rh=!(q>0&&t.q!=null)&&dw>1&&h>0&&t.h>0;let r;
  if(q>0&&t.q!=null)r=t.q>=q-.005?1:rq?Math.ceil((q-t.q)/(t.q/dw)-.05):Math.ceil(dur*(1-t.q/q));else r=rh?Math.ceil((h-t.h)/(t.h/dw)-.05):dur-dw;
  // si hoy ya hay parte de esta orden, lo que queda empieza mañana
  const d0=diasOf(o).some(d=>d.f===w0&&hR(d)!=null)?nextWD(addD(w0,1)):w0;return {f:finOf(d0,Math.max(1,r)),rit:rq||rh};}
/* ---------- Reprogramar ----------
   Coloca lo que queda por hacer a partir de hoy con lo que ya se sabe: ritmo real de lo empezado, material que falta,
   dependencias y operarios de cada empresa. Solo retrasa; nunca adelanta. No guarda nada: devuelve la propuesta */
function reprog(hoy=today()){const C=calC(),H=C.h||8,A=recs('ord').filter(o=>vivo(o)&&dates(o)&&(!S.plan||!planOf(o.planId)||obraOf(o.planId)===obraOf(S.plan.id))),use={},FN=new Map(),out=[],sin=[];
  const w0=nextWD(hoy),per=o=>(o.asg||[]).filter(a=>a.e&&a.n>0&&a.h>0),mark=(o,i,f)=>{for(const a of per(o))for(let s=i,k=0;s<=f&&k<900;s=addD(s,1),k++)if(isWD(s,C))(use[a.e]??={})[s]=((use[a.e]||{})[s]||0)+a.n*a.h;};
  const cabe=(o,i,f)=>per(o).every(a=>{const c=inscr(a.e,obraOf(o.planId));if(!c)return true;const L=Math.max(c*H,a.n*a.h)+.01;for(let s=i,k=0;s<=f&&k<900;s=addD(s,1),k++)if(isWD(s,C)&&((use[a.e]||{})[s]||0)+a.n*a.h>L)return false;return true;});
  const pon=(o,ini,fin,por)=>{mark(o,ini<w0?w0:ini,fin);FN.set(o.id,fin);if(ini!==o.ini||fin!==o.fin)out.push({o,ini,fin,por:uniq(por),d:lab0(o.fin,fin)});};
  const emp1=A.filter(o=>o.rini&&o.est!=='blo'),blo=A.filter(o=>o.est==='blo'),res=A.filter(o=>!o.rini&&o.est!=='blo').sort((a,b)=>a.ini.localeCompare(b.ini)||a.prio-b.prio||cmpN(a.cod,b.cod));
  for(const o of blo){sin.push({o,m:'parada, sin fecha para seguir'});FN.set(o.id,o.fin<w0?w0:o.fin);}
  for(const o of emp1){const {f,rit}=queda(o,hoy),fin=f>o.fin?f:o.fin;pon(o,o.ini,fin,f>o.fin?[rit?'al ritmo que lleva':'lo que queda por hacer']:[]);}
  let cola=res,g=0;while(cola.length&&g++<2000){let i=cola.findIndex(o=>(o.dep||[]).every(k=>!R.get(k)||!vivo(R.get(k))||FN.has(k)||!A.some(x=>x.id===k)));if(i<0)i=0;const o=cola.splice(i,1)[0],por=[],dur=o.dur||wdays(o.ini,o.fin)||1;let s=nextWD(o.ini);
    const mas=(f,t)=>{if(f&&f>s){s=nextWD(f);por.push(t);}};mas(w0,'la fecha ya ha pasado');
    for(const k of o.dep||[]){const p=R.get(k);if(p&&p.est!=='can')mas(addD(FN.get(k)||p.rfin||p.fin||s,1),`espera a ${p.cod}`);}
    for(const m of matF(o)){if(m.prev&&m.prev>=w0)mas(addD(m.prev,1),`llega ${m.des}`);else sin.push({o,m:`${m.des}: ${m.rec?'incompleto o sin contar: pon cuándo llega el resto':m.prev?`tenía que llegar el ${fday(m.prev)} y no hay fecha nueva`:'sin fecha de entrega'}`});}
    let k=0;while(!cabe(o,s,finOf(s,dur))&&k++<400){s=nextWD(addD(s,1));por.push(`${per(o).map(a=>eNm(a.e)).join(', ')} está en otra orden`);}
    pon(o,s,finOf(s,dur),por);}
  return {out:out.sort((a,b)=>a.ini.localeCompare(b.ini)),sin};}
async function reprogDlg(){await fresh();const {out,sin}=reprog(),d=win('↻ Reprogramar lo pendiente','plw');
  d.body.innerHTML=`<p class="meta">Con el ritmo real, el material que falta, las dependencias y los operarios de cada empresa. No se cambia nada hasta que lo aceptes. El plazo inicial se conserva para medir el retraso.</p>${sin.length?`<div class="plw1"><b>No se puede calcular bien:</b>${sin.map(x=>`<div>${esc(x.o.cod)} · ${esc(x.m)}</div>`).join('')}</div>`:''}${out.length?`<div class="tw"><table class="plt"><tr><th></th><th>Orden</th><th>Ahora</th><th>Propuesto</th><th class="n">Días</th><th>Por qué</th></tr>${out.map((x,i)=>`<tr><td><input type="checkbox" data-i="${i}" checked style="width:22px;min-width:22px"></td><td><b>${esc(x.o.cod)}</b> ${esc(x.o.des||cat(x.o.cat).n)}</td><td>${fc(x.o.ini)} → ${fc(x.o.fin)}</td><td><b>${fc(x.ini)} → ${fc(x.fin)}</b></td><td class="n">${x.d>0?'+':''}${x.d}</td><td>${esc(x.por.join(' · '))}</td></tr>`).join('')}</table></div>`:'<p class="plE">Todo encaja: no hay que mover nada.</p>'}`;
  d.foot.innerHTML=`<span style="flex:1"></span><button data-a="x">Cancelar</button>${out.length?'<button class="pri" data-b="ok">Mover las marcadas</button>':''}`;
  d.addEventListener('click',async e=>{if(!e.target.closest('[data-b=ok]'))return;const L=[...d.querySelectorAll('[data-i]:checked')].map(i=>out[+i.dataset.i]);if(!L.length){toast('No hay ninguna marcada');return;}
    const N=L.map(x=>{const old=R.get(x.o.id),o=clone(old),k=diff(o.ini,x.ini);o.ini=x.ini;o.fin=x.fin;o.dur=wdays(x.ini,x.fin);for(const a of o.asg||[]){if(a.ini)a.ini=addD(a.ini,k);if(a.fin)a.fin=addD(a.fin,k);}plazo0(o,old);hist(o,old);o.updated=Date.now();return o;});await put(...N);d.close();view();toast(`${N.length} orden(es) movidas`);});d.showModal();}

/* ---------- Ventanas ---------- */
function win(title,cls=''){const d=document.createElement('dialog');d.className='pld '+cls;d.innerHTML=`<div class="dh"><span>${title}</span><button data-a="x" style="background:none;color:#fff;border:none">✕</button></div><div class="db"></div><div class="df"></div>`;
  document.body.appendChild(d);d.addEventListener('close',()=>{if(d.contains(KB.box))kbHide();d.remove();});// fichas con vig(): si hay cambios sin guardar, se pregunta antes de cerrar (✕, Cancelar o Esc)
  let foto=null,ini='';d.vig=f=>{foto=f;ini=f();};const seguir=()=>!foto||foto()===ini||confirm('Hay cambios sin guardar. ¿Cerrar y perderlos?');
  d.addEventListener('cancel',e=>{if(e.target===d&&!seguir())e.preventDefault();});d.addEventListener('click',e=>{if(e.target.closest('[data-a=x]')&&seguir())d.close();});
  d.body=d.querySelector('.db');d.foot=d.querySelector('.df');return d;}
const lab=(t,h,c='')=>`<label class="${c}">${t}${h}</label>`,inp=(f,v,a='')=>`<input data-f="${f}" value="${esc(v??'')}" ${a}>`,num=(f,v,a='')=>inp(f,nf(v),'inputmode="decimal" '+a),dat=(f,v)=>`<input type="date" data-f="${f}" value="${esc(v||'')}">`;
const sel=(f,L,v,a='')=>`<select data-f="${f}" ${a}>${L.map(([k,t])=>`<option value="${esc(k)}" ${String(k)===String(v??'')?'selected':''}>${esc(t)}</option>`).join('')}</select>`;
const uniqL=L=>[...new Set(L.filter(Boolean))].sort(cmpN);
const encs=()=>uniqL([...recs('ord').map(o=>o.enc),...zList(S.plans).map(z=>z.g.enc)]),plantas=()=>uniqL([...obraPlts(S.plan?.folderId),...zList(S.plans).map(z=>z.g.planta)]);
const dl=(id,L)=>`<datalist id="${id}">${L.map(v=>`<option value="${esc(v)}">`).join('')}</datalist>`;
// empresas que trabajan en una obra; sin obra, todas
const empsOb=(ob=obHoy())=>{const E=fById(ob)?.emps,s=E&&new Set(E);return recs('emp').filter(e=>!s||s.has(e.id)).sort((a,b)=>cmpN(a.n,b.n));};
const empL=(v,t='Sin asignar',todas)=>{const L=empsOb(todas?'':undefined);return [['',t],...L.map(e=>[e.id,e.n]),...(v&&!L.some(e=>e.id===v)?[[v,emp(v)?emp(v).n+' (no está en esta obra)':'(empresa borrada)']]:[])];};
// guarda cambios en carpetas sin tocar ↶: son datos de la obra, no pasos del dibujo
async function gFol(L){if(!L.length)return;L=L.map(f=>({...f,ts:Date.now()}));await fPut(L.map(f=>['folders',f]));for(const f of L){const a=fById(f.id);if(a)Object.assign(a,f);}}
// operarios inscritos de una empresa en una obra. Sin dato propio, vale el general de la ficha (empresas de antes de la V78); 0 = sin indicar
const inscr=(id,ob=obHoy())=>(fById(ob)?.ecap?.[id]??emp(id)?.cap)||null;
const inscrPon=async(ob,E)=>{const f=fById(ob);if(f&&Object.keys(E).length)await gFol([{...f,ecap:{...f.ecap,...E}}]);};
const empAdd=async(ob,ids)=>{const f=fById(ob);if(!f)return 0;const N=ids.filter(i=>!f.emps?.includes(i));if(N.length)await gFol([{...f,emps:[...(f.emps||[]),...N]}]);return N.length;};
// un plano que cambia de obra lleva consigo las empresas de sus órdenes, partes y rutas
async function empSigue(pid){const ob=obraOf(pid);if(ob)await empAdd(ob,uniq([...R.values()].filter(r=>r.planId===pid).flatMap(r=>[...(r.asg||[]).map(a=>a.e),r.e,r.emp])).filter(emp));}
async function setCal(ob,cal){const f=fById(ob);if(f)await gFol([{...f,cal}]);else await put({...cfg(),cal});}
const calEd=async(fn,ob=obHoy())=>{const c=clone(calC(ob));if(fn(c)===false)return;await setCal(ob,c);view();drawMarks();};
// obras de antes de la V67: se quedan con las empresas y el calendario que ya usaban
async function fijaObras(){const N=[];for(const f of await dbAll('folders'))if(!f.parentId&&(!f.cal||!f.emps)){const u=JSON.stringify([...R.values()].filter(r=>r.planId&&obraOf(r.planId)===f.id));
    N.push({...f,cal:f.cal||clone(cfg().cal),emps:f.emps||recs('emp').filter(e=>!/\(piloto\)$/.test(e.n)||u.includes(e.id)).map(e=>e.id).sort()});}
  if(N.length)try{await gFol(N);}catch(e){console.warn('obras',e);}}
// lo que le falta a una obra para trabajar en ella
const obDes=ob=>new Set([ob,...descIds(ob)]);
const obPart=ob=>{const I=obDes(ob);return catGet().filter(c=>c.obr?.some(i=>I.has(i)));};
function obDatos(ob){const I=obDes(ob),f=fById(ob),c=calC(ob),m=pzMin(ob);return {plts:pltSort(S.folders.filter(a=>I.has(a.id)).flatMap(a=>a.plts||[]),ob),emps:empsOb(ob).length,part:obPart(ob).filter(c=>!c.con?.some(i=>I.has(i))).length,con:obPart(ob).filter(c=>c.con?.some(i=>I.has(i))).length,cal:c,min:m,f};}
function obFalta(ob){const d=obDatos(ob);return [!d.plts.length&&'plantas',!d.emps&&'empresas',!d.part&&'partidas',!d.cal.fest.length&&'festivos'].filter(Boolean);}
const nErr=t=>{alert(`«${t}» no es un número válido (usa coma para los decimales).`);return true;};
async function newEmp(ob=obHoy()){const n=await ask('Nueva empresa','Nombre de la empresa o subcontrata','');if(!n?.trim())return null;const x=recs('emp').find(e=>fold(e.n)===fold(n.trim()));if(x){toast(await empAdd(ob,[x.id])?`«${x.n}» ya la tenías: añadida a esta obra`:'Ya existe');return x;}
  const e={id:uid(),k:'emp',n:n.trim(),esp:'',cap:null,c:PCOLORS[recs('emp').length%PCOLORS.length],obs:''};await put(e);await empAdd(ob,[e.id]);return e;}

/* ---------- Elegir zonas u órdenes de una lista ---------- */
function pick(title,groups,on,ok){return new Promise(res=>{const d=win(title),s=new Set(on);let v=null;
  d.body.innerHTML=`<input id="pkQ" placeholder="Filtrar…"><div class="pk">${groups.map(([g,L])=>`<h4>${esc(g)} <button data-g="1" type="button">Todas</button></h4>`+L.map(([k,t,m])=>`<label class="pki"><input type="checkbox" value="${esc(k)}" ${s.has(k)?'checked':''}><span>${esc(t)}${m?`<small>${esc(m)}</small>`:''}</span></label>`).join('')).join('')||'<p>No hay nada que elegir.</p>'}</div>`;
  d.foot.innerHTML=`<button data-a="x">Cancelar</button><button class="pri" data-ok>${ok||'Aceptar'}</button>`;
  d.querySelector('#pkQ').oninput=e=>{const q=fold(e.target.value);d.querySelectorAll('.pki').forEach(l=>l.style.display=fold(l.textContent).includes(q)?'':'none');};
  d.addEventListener('click',e=>{if(e.target.closest('[data-g]')){let n=e.target.closest('h4').nextElementSibling;const L=[];while(n&&n.classList.contains('pki')){if(n.style.display!=='none')L.push(n.querySelector('input'));n=n.nextElementSibling;}const all=L.every(i=>i.checked);L.forEach(i=>i.checked=!all);}
    if(e.target.closest('[data-ok]')){v=[...d.querySelectorAll('.pki input:checked')].map(i=>i.value);d.close();res(v);}});
  d.addEventListener('close',()=>res(v));d.showModal();});}
async function pickZ(cur,title='Zonas de la orden'){const g=[],P=obraPlans(),U=recs('uni').filter(u=>u.z.some(z=>zReg(z)&&P.some(p=>p.id===z.p)));
  if(U.length)g.push(['Unidades de planificación',U.map(u=>['u:'+u.id,u.n,u.z.length+' zona(s)'])]);
  for(const p of P){const L=(planOf(p.id)?.regions||[]).slice().sort((a,b)=>cmpN(rNm(a),rNm(b)));if(L.length)g.push([planLabel(p),L.map(r=>[p.id+'|'+r.id,rNm(r),[r.planta,r.esp].filter(Boolean).join(' · ')])]);}
  const v=await pick(title,g,cur.map(zk));if(!v)return null;const o=new Map();for(const k of v){if(k.startsWith('u:'))R.get(k.slice(2)).z.filter(zReg).forEach(z=>o.set(zk(z),z));else{const [p,r]=k.split('|');o.set(k,{p,r});}}
  // las zonas borradas que ya estaban se conservan: guardan el histórico
  return [...cur.filter(z=>!zReg(z)),...o.values()];}

/* ---------- Ficha de zona ---------- */
async function zoneDlg(p,r){await fresh();const d=win(`Zona ${esc(rNm(r))}`),z={p:p.id,r:r.id},os=recs('ord').filter(o=>o.z.some(x=>zk(x)===zk(z))).sort((a,b)=>(a.ini||'9')<(b.ini||'9')?-1:1);
  const ms=(p.id===S.plan?.id?S.marks:await dbByPlan(p.id)).filter(m=>m.page===r.page&&m.x!=null&&r.polys.some(P=>inPoly(P,m.x,m.y))),eq=ms.filter(m=>m.mod==='cx'),md=ms.filter(m=>m.mod==='med'),sg=ms.filter(m=>m.mod==='seg'&&!m.hl&&!isClosed(m));
  const hr=os.map(o=>[o,o.z.find(x=>zk(x)===zk(z)),real(o)]),hh=hr.map(([,,t])=>t.z.get(zk(z))?.h).filter(v=>v!=null),hp=hr.map(([,x])=>x.h).filter(v=>v!=null),E=uniqL(os.flatMap(o=>(o.asg||[]).map(a=>eNm(a.e))));
  d.body.innerHTML=`<div class="two">${lab('Código',inp('cod',r.cod,'placeholder="B3P03-101"'))}${lab('Nombre',inp('name',r.name))}</div>
    <div class="two">${lab('Planta',inp('planta',r.planta,'list="dlPlt" placeholder="B3P03"'))}${lab('Tipo de espacio',inp('esp',r.esp,'list="dlTip"'))}</div>
    <div class="two">${lab('Encargado',inp('enc',r.enc,'list="dlEnc"'))}${lab('Estado de la zona',sel('est',Object.entries(ZF),r.est||''))}</div>${lab('UTA o sistema (opcional): lo que midas en esta zona la lleva puesta',inp('uta',r.uta,'list="dlUtaZ" placeholder="Ej.: UTA-24E"'))}${dl('dlUtaZ',await utas())}${lab('Observaciones',`<textarea data-f="obs" rows="2">${esc(r.obs||'')}</textarea>`)}
    ${dl('dlPlt',plantas())}${dl('dlTip',uniqL([...TIPOS,...zList(S.plans).map(x=>x.g.esp)]))}${dl('dlEnc',encs())}<div class="meta">${esc(planLabel(p))} · pág. ${esc(r.page)}</div>
    <h4>Actividades (${os.length})</h4>${hr.map(([o,x,t])=>{const c=t.z.get(zk(z))||{};return `<button class="plo" data-o="${esc(o.id)}"><i style="background:${esc(cat(o.cat).c)}"></i><span><b>${esc(o.cod)}</b> ${esc(cat(o.cat).n)}${o.des?' · '+esc(o.des):''}<small>${fc(o.ini)} → ${fc(o.fin)} · ${esc((o.asg||[]).map(a=>eNm(a.e)).join(' + ')||'Sin empresa')} · ${qt(c.q??null,o.ud)} de ${qt(x.q,o.ud)}</small></span>${bad(estZ(x.est))}</button>`;}).join('')||'<p class="meta">Ninguna orden usa esta zona.</p>'}
    <div class="meta"><b>Empresas:</b> ${esc(E.join(', ')||'—')} · <b>Horas previstas en la zona:</b> ${hp.length?ht(sum(hp)):'— (no repartidas)'} · <b>Horas reales en la zona:</b> ${hh.length?ht(sum(hh)):'—'}</div>
    ${(L=>L.length?`<h4>Días trabajados (${new Set(L.map(x=>x.f)).size})</h4><div class="meta">${L.slice(0,6).map(x=>`${fday(x.f)} · ${esc(eNm(x.e))} · ${nf(x.rn)||'?'} op. · ${(v=>v!=null?ht(v):'horas compartidas con otras zonas')(hDe(x,zsOf(x).find(q=>zk(q)===zk(z))))}`).join('<br>')}${L.length>6?`<br>… y ${L.length-6} parte(s) más`:''}</div>`:'')(recs('dia').filter(x=>hR(x)!=null&&zsOf(x).some(q=>zk(q)===zk(z))).sort((a,b)=>a.f<b.f?1:-1))}
    ${ms.length?`<div class="meta"><b>Dentro de la zona:</b> ${[md.length?`${md.length} medición(es)`:'',eq.length?`${eq.length} equipo(s) de comisionado: ${esc(eq.map(m=>m.name||'nº '+m.n).join(', '))}`:'',sg.length?`${sg.length} incidencia(s) abierta(s)`:''].filter(Boolean).join(' · ')||'solo avances pintados'}</div>`:''}`;
  d.foot.innerHTML=`<button class="dan" data-b="del">Eliminar</button>${p.id===S.plan?.id?'<button data-b="edit">Contorno</button><button data-b="cut">Dividir</button>':''}<button data-b="dup">⧉ Duplicar</button><button data-b="ord">＋ Orden</button><span style="flex:1"></span><button class="pri" data-b="save">Guardar</button>`;
  const save=async()=>{const v={};d.querySelectorAll('[data-f]').forEach(i=>v[i.dataset.f]=i.value.trim());if(!v.name){alert('Pon un nombre a la zona.');return false;}
    if(v.cod){const x=zList(obraPlans()).find(q=>q.g!==r&&q.r!==r.id&&fold(q.g.cod||'')===fold(v.cod));if(x&&!confirm(`El código ${v.cod} ya lo tiene «${x.g.name}» (${planLabel(planOf(x.p))}). ¿Usarlo igualmente?`))return false;}
    v.uta=await utaFix(v.uta);const old=r.name,oU=r.uta||'',ops=[];Object.assign(r,v);if(!v.uta)delete r.uta;if(old!==v.name&&p.id===S.plan?.id){const L=S.marks.filter(m=>m.zona===old&&m.mod==='seg');if(L.length&&confirm(`¿Cambiar también «${old}» → «${v.name}» en ${L.length} marca(s) de Seguimiento?`))ops.push(...L.map(m=>({s:'marks',v:{...m,zona:v.name,updated:Date.now()}})));}
    if(v.uta&&v.uta!==oU){const L=(await dbByPlan(p.id)).filter(m=>m.mod==='med'&&!m.hl&&!m.ais&&(m.zona===old||m.zona===v.name)&&(!m.uta||m.uta===oU));if(L.length&&confirm(`¿Poner ${v.uta} también en ${L.length} medición(es) que ya hay en esta zona?`))ops.push(...L.map(m=>({s:'marks',v:{...m,uta:v.uta,updated:Date.now()}})));}
    if(v.planta)localStorage.setItem('plPlt_'+p.id,v.planta);await savePlan(p,ops);if(ops.length)S.marks=await dbByPlan(S.plan.id);return true;};
  d.addEventListener('click',async e=>{const o=e.target.closest('[data-o]'),b=e.target.closest('[data-b]')?.dataset.b;if(o){if(await save()){d.close();ordDlg(R.get(o.dataset.o));}return;}if(!b)return;
    if(b==='del'){if(os.length&&!confirm(`«${rNm(r)}» está en ${os.length} orden(es): ${os.map(x=>x.cod).join(', ')}. Se conservan con sus horas y cantidades, pero la zona saldrá como «borrada». ¿Eliminarla?`)||!os.length&&!confirm(`¿Eliminar la zona «${rNm(r)}»? Las marcas no se tocan.`))return;
      const ops=os.map(x=>({s:'pln',v:{...x,z:x.z.map(q=>zk(q)===zk(z)?{...q,nm:rNm(r)}:q)}}));p.regions=p.regions.filter(x=>x.id!==r.id);await savePlan(p,ops);d.close();redrawAll();toast('Zona eliminada');return;}
    if(!await save())return;d.close();if(b==='save'){redrawAll();toast('Zona guardada');}
    if(b==='edit')startEdit(r);if(b==='cut'){T.r=r;setMode('pl-cut');}if(b==='ord')ordDlg(newOrd([z]));
    if(b==='dup'){const n=clone(r);n.id=uid();n.name+=' (copia)';n.cod='';n.pl=1;delete n.of;const B=bbox(n.polys.flat()),dx=Math.min(.02,1-B[2]),dy=Math.min(.02,1-B[3]);n.polys.forEach(P=>P.forEach(q=>{q.x+=dx;q.y+=dy;}));p.regions.push(n);await savePlan(p);if(p.id===S.plan?.id){startEdit(n);toast('Arrastra la copia a su sitio y ponle nombre al tocarla');}}});
  d.vig(()=>[...d.querySelectorAll('[data-f]')].map(i=>i.value.trim()).join('\n'));d.showModal();}

/* ---------- Dibujo sobre el plano: zonas, contorno, dividir, ruta ---------- */
const T={pts:[],cur:null,r:null,h:null,H:[],rut:null};   // borrador en curso
const Z_MIN=.0002;
// punto donde se levanta el dedo
const p2=e=>relPt(e);
let pid=null,SEL=new Set(),selOn=false;
const clearT=()=>{T.mv=null;T.pts=[];T.cur=null;T.r=null;T.h=null;T.H=[];T.rut=null;T.nb={};T.v=null;T.ent=false;T.sue=false;pid=null;};
const cl=v=>Math.min(1,Math.max(0,v)),near=(a,b,px)=>{const q=ov.getBoundingClientRect();return Math.hypot((a.x-b.x)*q.width,(a.y-b.y)*q.height)<px;};
function startEdit(r){setMode('pl-edi');T.r=clone(r);T.H=[];T.nb={};T.v=null;T.ent=false;bar();drawMarks();}
/* Ajuste de contornos: las esquinas que dos zonas comparten se mueven juntas, las sueltas se pegan a la zona vecina y los lados nunca quedan cruzados */
const foto=()=>JSON.stringify([T.r.polys,T.nb]),revive=s=>{const [p,n]=JSON.parse(s);T.r.polys=p;T.nb=n;};
const vecinas=()=>(S.plan.regions||[]).filter(r=>r.page===S.page&&r.id!==T.r?.id).map(r=>({id:r.id,polys:T.nb?.[r.id]||r.polys}));
const pxd=(a,b)=>{const q=ov.getBoundingClientRect();return Math.hypot((a.x-b.x)*q.width,(a.y-b.y)*q.height);};
// se pega a la esquina o al lado más cercano de otra zona; si no hay, se alinea con las esquinas de al lado
function iman(p,al=[],sin=new Set()){const q=ov.getBoundingClientRect(),W=q.width,H=q.height;let v=null,l=null;
  for(const r of vecinas()){if(sin.has(r.id))continue;for(const P of r.polys)P.forEach((a,i)=>{const d=pxd(a,p);if(d<14&&(!v||d<v.d))v={x:a.x,y:a.y,d};
    const c=P[(i+1)%P.length],dx=(c.x-a.x)*W,dy=(c.y-a.y)*H,t=Math.max(0,Math.min(1,((p.x-a.x)*W*dx+(p.y-a.y)*H*dy)/(dx*dx+dy*dy||1))),b={x:a.x+t*(c.x-a.x),y:a.y+t*(c.y-a.y)},e=pxd(b,p);if(e<9&&(!l||e<l.d))l={...b,d:e};});}
  const s=v||l;if(s)return {x:s.x,y:s.y};const o={x:cl(p.x),y:cl(p.y)};let mx=6,my=6;for(const a of al){const dx=Math.abs(a.x-p.x)*W,dy=Math.abs(a.y-p.y)*H;if(dx<mx){mx=dx;o.x=a.x;}if(dy<my){my=dy;o.y=a.y;}}return o;}
const alLado=(p,a,c)=>{const q=ov.getBoundingClientRect(),dx=(c.x-a.x)*q.width,dy=(c.y-a.y)*q.height,t=Math.max(0,Math.min(1,((p.x-a.x)*q.width*dx+(p.y-a.y)*q.height*dy)/(dx*dx+dy*dy||1)));return {x:a.x+t*(c.x-a.x),y:a.y+t*(c.y-a.y)};};
const cruzan=(a,b,c,d)=>{const s=(p,q,r)=>Math.sign(((q.x-p.x)*(r.y-p.y)-(q.y-p.y)*(r.x-p.x)).toFixed(12));return s(a,b,c)*s(a,b,d)<0&&s(c,d,a)*s(c,d,b)<0;};
// deshace los cruces dándole la vuelta al tramo cruzado: el contorno conserva todas sus esquinas
function descruza(P){const n=P.length;let k=0;for(let i=0;i<n&&k<300;i++)for(let j=i+2;j<n;j++){if(i===0&&j===n-1)continue;if(cruzan(P[i],P[i+1],P[j],P[(j+1)%n])){P.splice(i+1,j-i,...P.slice(i+1,j+1).reverse());k++;i=-1;break;}}return k;}
async function edSave(){const S0=S.plan,r=S0?.regions?.find(x=>x.id===T.r?.id);if(!r)return;T.H=[];T.r.polys.forEach(descruza);r.polys=T.r.polys;const ids=new Set([r.id]);
  for(const [id,p] of Object.entries(T.nb||{})){const v=S0.regions.find(x=>x.id===id);if(v){v.polys=p;ids.add(id);}}
  const rp=await reparte(recs('ord').filter(o=>o.z.some(z=>z.p===S0.id&&ids.has(z.r))));await savePlan(S0,rp);await marcasAlDia(rp);return ids.size-1;}
const poly=()=>T.r?.polys;
function hitV(p){let b=null;(poly()||[]).forEach((P,i)=>P.forEach((q,j)=>{const R0=ov.getBoundingClientRect(),d=Math.hypot((q.x-p.x)*R0.width,(q.y-p.y)*R0.height);if(d<24&&(!b||d<b.d))b={i,j,d};}));return b;}
function hitE(p){const R0=ov.getBoundingClientRect(),W=R0.width,H=R0.height;let b=null;(poly()||[]).forEach((P,i)=>P.forEach((a,j)=>{const c=P[(j+1)%P.length],ax=a.x*W,ay=a.y*H,dx=c.x*W-ax,dy=c.y*H-ay,t=Math.max(0,Math.min(1,((p.x*W-ax)*dx+(p.y*H-ay)*dy)/(dx*dx+dy*dy||1))),d=Math.hypot(ax+t*dx-p.x*W,ay+t*dy-p.y*H);if(d<14&&(!b||d<b.d))b={i,j:j+1,d};}));return b;}
function down(e,p){pid=e.pointerId;const m=S.mode;
  if(m==='pl-mov'){if(T.mv)T.h={s:p,dx:T.mv.dx,dy:T.mv.dy};return;}
  if(m==='pl-edi'){T.tp=p;if(!T.r)return;const f=foto();
    if(T.ent){if(T.r.polys.some(P=>inPoly(P,p.x,p.y))){T.H.push(f);T.h={t:'m',s:p,o:clone(T.r.polys)};}return;}
    // vecinas que tocan esa esquina; si la tocan por un lado, se les crea ahí la esquina para que no quede hueco
    const junto=(i,j)=>{const q=T.r.polys[i][j],co=[];if(T.sue)return co;for(const r of vecinas())r.polys.forEach((P,a)=>{let k=P.findIndex(c=>pxd(c,q)<1.5||Math.abs(c.x-q.x)<3e-4&&Math.abs(c.y-q.y)<3e-4);
        if(k<0){k=P.findIndex((c,b)=>pxd(alLado(q,c,P[(b+1)%P.length]),q)<1.5);if(k<0)return;k++;(T.nb[r.id]??=clone(r.polys))[a].splice(k,0,{x:q.x,y:q.y});}co.push([r.id,a,k]);});return co;};
    const v=hitV(p);if(v){const q=T.r.polys[v.i][v.j];T.H.push(f);T.h={...v,t:'v',s:p,o:{x:q.x,y:q.y},co:junto(v.i,v.j)};return;}
    const k=hitE(p);if(k){T.H.push(f);const P=T.r.polys[k.i],q=alLado(p,P[k.j-1],P[k.j%P.length]);P.splice(k.j,0,q);T.h={i:k.i,j:k.j,t:'v',s:p,o:{x:q.x,y:q.y},co:junto(k.i,k.j),on:true};drawMarks();}return;}
  if(m==='pl-pol'){let g=-1,b=20;T.pts.forEach((q,i)=>{const d=pxd(q,p);if(d<b){b=d;g=i;}});if(g>=0){T.h={t:'p',g,s:p,o:T.pts[g]};return;}}
  T.cur={a:p,b:p,pts:[p],sx:e.clientX,sy:e.clientY};}
function move(e,p){const h=T.h;
  if(S.mode==='pl-mov'){if(h&&T.mv){T.mv.dx=h.dx+p.x-h.s.x;T.mv.dy=h.dy+p.y-h.s.y;redraw();}return;}
  if(S.mode==='pl-pol'&&h?.t==='p'){if(!h.on&&near(h.s,p,6))return;h.on=true;const n=T.pts.length;T.pts[h.g]=iman({x:h.o.x+p.x-h.s.x,y:h.o.y+p.y-h.s.y},n>1?[T.pts[(h.g+1)%n],T.pts[(h.g+n-1)%n]]:[]);redraw();return;}
  if(S.mode==='pl-edi'){if(!h)return;if(h.t==='v'){if(!h.on&&near(h.s,p,5))return;h.on=true;h.mv=true;const P=T.r.polys[h.i],n=P.length;   // se arrastra desde donde se cogió, sin saltar bajo el dedo
      const q=iman({x:h.o.x+p.x-h.s.x,y:h.o.y+p.y-h.s.y},[P[(h.j+1)%n],P[(h.j+n-1)%n]],new Set(h.co.map(c=>c[0])));P[h.j]=q;
      for(const [id,a,b] of h.co){const N=T.nb[id]??=clone(S.plan.regions.find(r=>r.id===id).polys);N[a][b]={x:q.x,y:q.y};}}
    else{const B=bbox(h.o.flat()),dx=Math.max(-B[0],Math.min(1-B[2],p.x-h.s.x)),dy=Math.max(-B[1],Math.min(1-B[3],p.y-h.s.y));h.on=h.on||!near(h.s,p,5);if(h.on)T.r.polys=h.o.map(P=>P.map(q=>({x:q.x+dx,y:q.y+dy})));}redraw();return;}
  if(!T.cur)return;T.cur.b=p;if(S.mode==='pl-rut')T.cur.pts.push(p);redraw();}
async function up(e,cancel){const m=S.mode,c=T.cur,h=T.h;pid=null;T.cur=null;T.h=null;
  if(m==='pl-mov'){if(cancel&&h&&T.mv){T.mv.dx=h.dx;T.mv.dy=h.dy;redraw();}return;}
  if(m==='pl-pol'&&h?.t==='p'){if(cancel){if(h.on)T.pts[h.g]=h.o;}else if(!h.on&&!h.g&&T.pts.length>2){await endPol();return;}bar();redraw();return;}
  if(m==='pl-edi'){const tp=T.tp;T.tp=null;
    if(!h){ // tocar otra zona pasa a ajustarla; lo hecho en esta se guarda
      if(!cancel&&tp&&near(tp,p2(e),12)){const z=hitZ(tp);if(z&&z.id!==T.r?.id){if(T.H.length)await edSave();startEdit(z);}}return;}
    if(cancel||!h.on){const o=T.H.pop();if(o)revive(o);}
    if(!cancel&&h.t==='v'){T.v={i:h.i,j:h.j};
      if(h.mv){const P=T.r.polys[h.i],n=P.length,q=P[h.j];
        // soltarla encima de la de al lado las une en una
        if(n>3&&!h.co.length&&[P[(h.j+1)%n],P[(h.j+n-1)%n]].some(a=>pxd(a,q)<8)){P.splice(h.j,1);T.v=null;toast('Esquinas unidas');}
        let k=descruza(P);for(const id of new Set(h.co.map(c=>c[0])))(T.nb[id]||[]).forEach(N=>k+=descruza(N));if(k){const j=P.findIndex(a=>a.x===q.x&&a.y===q.y);T.v=j<0?null:{i:h.i,j};toast('Se cruzaban dos lados: los he ordenado · ↶ lo deshace');}}}
    bar();redraw();return;}
  if(!c||cancel){redraw();return;}
  if(m==='pl-rec'){const x=Math.min(c.a.x,c.b.x),y=Math.min(c.a.y,c.b.y),w=Math.abs(c.a.x-c.b.x),k=Math.abs(c.a.y-c.b.y);redraw();if(w*k<Z_MIN*.05||near(c.a,c.b,12)){toast('Arrastra de esquina a esquina para dibujar la zona');return;}
    await newZone([[{x,y},{x:x+w,y},{x:x+w,y:y+k},{x,y:y+k}]]);return;}
  if(m==='pl-pol'){const L=T.pts;T.pts.push(iman(c.b,L.length?[L[L.length-1],L[0]]:[]));bar();redraw();return;}
  if(m==='pl-cut'){redraw();if(near(c.a,c.b,20)){toast('Arrastra una línea que cruce la zona de lado a lado');return;}await cutZone(c.a,c.b);return;}
  if(m==='pl-rut'){const far=c.pts.some(q=>!near(q,c.a,14));const L=far?simplify(c.pts,3/S.scale):[c.b];T.H.push(T.pts.length);
    const at=q=>{const r=hitZ(q);return r&&(!T.pts.some(t=>t.r===r.id))?r.id:'';};
    L.forEach((q,i)=>T.pts.push({x:q.x,y:q.y,...(i===0||i===L.length-1?{r:at(q)}:{})}));bar();redraw();}}
async function endPol(){if(T.pts.length<3){toast('Una zona necesita al menos 3 puntos');return;}const P=T.pts;T.pts=[];if(descruza(P))toast('Se cruzaban dos lados: los he ordenado');await newZone([P]);bar();}
async function newZone(polys){const p=S.plan,n=await ask('Nombre de la zona','Ej.: Habitación 101, Pasillo norte. El código, la planta y lo demás se rellenan al tocar la zona','');
  if(n==null||!n.trim()){redraw();if(n!=null)toast('Sin nombre no se guarda');return;}
  const r={id:uid(),page:S.page,name:n.trim(),polys,pl:1,cod:'',planta:localStorage.getItem('plPlt_'+p.id)||'',esp:TIPOS.find(t=>fold(n).startsWith(fold(t).slice(0,6)))||'',enc:'',obs:'',est:''};
  p.regions=[...(p.regions||[]),r];await savePlan(p);redrawAll();toast(`Zona «${r.name}» creada · sigue dibujando`);}
// corta por la recta que pasa por a y b: cada lado se queda con su parte
function clip(P,a,b,s){const W=S.pw,H=S.ph,f=p=>s*((b.x-a.x)*W*(p.y-a.y)*H-(b.y-a.y)*H*(p.x-a.x)*W),out=[];
  P.forEach((p,i)=>{const q=P[(i+1)%P.length],u=f(p),v=f(q);if(u>=0)out.push({x:p.x,y:p.y});if(u>=0!==v>=0){const t=u/(u-v);out.push({x:p.x+t*(q.x-p.x),y:p.y+t*(q.y-p.y)});}});return out;}
// zonas iguales en dos planos de la misma planta: se copian juntas y se arrastran hasta encajar, sin volver a dibujarlas
async function copyZ(){if(!S.plan||S.home){toast('Abre primero el plano al que quieres llevar las zonas');return;}let k=plantaDe(S.plan);
  if(!k)return pidePlt(copyZ);
  const L=zMisma(),sin=conZonas().filter(p=>!plantaDe(p));
  if(!L.length&&!sin.length){const Z=conZonas();alert(`Ningún otro plano de ${k} tiene zonas en esta obra.\n\n`+(Z.length?`Con zonas hay:\n${Z.slice(0,8).map(p=>`· ${planLabel(p)}: ${plantaDe(p)}`).join('\n')}${Z.length>8?`\n· y ${Z.length-8} más`:''}\n\nSi alguna planta está mal, cámbiala en Inicio › Datos de la obra.`:'Todavía no hay zonas dibujadas en otros planos.'));return;}
  actMenu(`Zonas de otro plano de ${k}`,[...L,...sin].map(p=>({t:`${planLabel(p)} · ${planOf(p.id).regions.length} zona(s)${plantaDe(p)?'':' · sin planta indicada'}`,fn:()=>copyPick(planOf(p.id))})));}
// planos de la misma obra y planta que ya tienen zonas: conductos y tubería de P00 las pueden compartir; S01 no las ve
const conZonas=()=>obraPlans().filter(p=>p.id!==S.plan.id&&p.kind!=='nb'&&(planOf(p.id)?.regions||[]).length),zMisma=()=>{const k=plantaDe(S.plan);return k?conZonas().filter(p=>plantaDe(p)===k):[];};
async function copyPick(p){const ya=new Set((S.plan.regions||[]).filter(r=>r.page===S.page).map(r=>fold(r.name))),hs=[...new Set(p.regions.map(r=>r.page))].sort((a,b)=>a-b),pg=hs.includes(S.page)?S.page:hs[0],L=p.regions.filter(r=>r.page===pg&&!ya.has(fold(r.name)));if(!L.length){toast('Este plano ya tiene todas esas zonas');return;}
  const v=await pick('¿Qué zonas copias?',[[planLabel(p)+(hs.length>1?` · solo la hoja ${pg} (de ${hs.length} con zonas)`:''),L.map(r=>[r.id,rNm(r),r.esp||''])]],L.map(r=>r.id),'Copiar');if(v?.length)await copyFrom(p,new Set(v));}
// el plano no dice su planta: se elige de las de la obra y se sigue
function pidePlt(sigue,no){const id=S.plan.id,ob=ancestors(S.plan.folderId).pop()?.id,pon=async t=>{await setPlanta(id,t);if(ob)await pltAdd(ob,[t]);if(S.plan?.id===id)sigue();};
  actMenu('¿De qué planta es este plano?',[...obraPlts(S.plan.folderId).map(t=>({t,fn:()=>pon(t)})),{t:'✎ Otra…',fn:async()=>{const t=(await ask('¿De qué planta es este plano?','Así se ofrecen las zonas de los planos de la misma planta. Ej.: P00, S01, CUB, Entreplanta',''))?.trim().slice(0,40);if(t)await pon(t);}},...(no?[{t:'Dibujar sin indicarla',fn:no}]:[])]);}
// al ir a dibujar la primera zona de un plano: aprovechar las de su planta o hacer otras
function zPrimera(m){if((S.plan.regions||[]).some(r=>r.page===S.page)||S.zNo?.has(S.plan.id))return false;const L=zMisma(),k=plantaDe(S.plan),no=()=>{(S.zNo??=new Set()).add(S.plan.id);setMode(m);};
  if(!L.length){if(!conZonas().length)return false;if(!k){pidePlt(()=>{if(!zPrimera(m))setMode(m);},no);return true;}
    toast(`Ningún otro plano de ${k} tiene zonas todavía: dibújalas aquí`);return false;}
  actMenu(`Zonas de ${plantaDe(S.plan)}: ya las hay en otro plano`,[...L.map(p=>({t:`Aprovechar las de ${planLabel(p)} · ${planOf(p.id).regions.length} zona(s)`,fn:()=>copyPick(planOf(p.id))})),{t:'Dibujar otras para este plano',fn:no}]);return true;}
// plano recién cargado: si otro de su planta ya tiene zonas, se ofrecen
function zOffer(){if(!S.plan||S.plan.kind==='nb'||(S.plan.regions||[]).length)return;const L=zMisma();if(!L.length)return;
  actMenu(`${plantaDe(S.plan)}: ya hay zonas en otro plano. ¿Las traes?`,[...L.map(p=>({t:`Copiar las de ${planLabel(p)} · ${planOf(p.id).regions.length} zona(s)`,fn:()=>{setMod('pln');copyPick(planOf(p.id));}})),{t:'Ahora no',fn:()=>toast('Puedes hacerlo después: Planificación › ⋯ Más › Copiar las zonas de otro plano')}]);}
async function copyFrom(p,ids){const ya=new Set((S.plan.regions||[]).filter(r=>r.page===S.page).map(r=>fold(r.name))),R0=ids?p.regions.filter(r=>ids.has(r.id)):p.regions,pg=R0.some(r=>r.page===S.page)?S.page:R0[0].page,L=R0.filter(r=>r.page===pg&&!ya.has(fold(r.name))).map(r=>{const n=clone(r);n.id=uid();n.page=S.page;n.pl=1;delete n.of;return n;});
  if(!L.length){toast('Este plano ya tiene todas esas zonas');return;}
  // misma escala en papel aunque la hoja tenga otro tamaño
  let F=null;try{const d=await loadPdf(await dbGet('plans',p.id)),h=await d.getPage(pg),v=h.getViewport({scale:1}),c1=p.cal?.[pg]?.mpp,c2=S.plan.cal?.[S.page]?.mpp,k=c1&&c2?c1/c2:1;try{F=ejesFit(await ejesTxt(h),await ejesTxt(await S.pdf.getPage(S.page)),k);}catch(e){console.warn('ejes',e);}d.destroy?.();for(const r of L)for(const P of r.polys)for(const q of P){q.x=q.x*v.width*k/S.pw;q.y=q.y*v.height*k/S.ph;}}
  catch(e){console.warn('copiar zonas',e);toast('No se ha podido leer el PDF de origen: las zonas pueden no salir a escala');}
  VW.v='plano';view();setMode('pl-mov');T.mv={L,dx:F?F.dx/S.pw:0,dy:F?F.dy/S.ph:0};bar();drawMarks();toast(F?`${L.length} zona(s) encajadas con ${F.n} ejes del plano (${F.e}). Compruébalo, arrastra si hace falta y pulsa «Dejar aquí»`:`${L.length} zona(s): arrástralas hasta que encajen y pulsa «Dejar aquí»`);}
// los rótulos de los ejes (A, B, C1…) están en los dos planos: su desfase es lo que hay que mover las zonas
async function ejesTxt(h){const v=h.getViewport({scale:1});return (await h.getTextContent()).items.filter(i=>/^(?=.*[A-Z0-9])[A-Z]{0,2}\d{0,2}$/.test((i.str||'').trim())).map(i=>{const [x,y]=v.convertToViewportPoint(i.transform[4],i.transform[5]);return {t:i.str.trim(),x,y};}).slice(0,1500);}
// un eje se puede rotular más lejos o más cerca, pero siempre sobre su línea: los puestos en fila (A, B, C…) dan el desfase horizontal y los puestos en columna (1, 2, 3…), el vertical
function ejesFit(A,B,k){const uno=(c,o)=>{const al=L=>L.filter(a=>new Set(L.filter(b=>b.t!==a.t&&Math.abs(b[o]-a[o])<3).map(b=>b.t)).size>=2),P=al(A),Q=al(B),V=[];
    for(const a of P)for(const b of Q)if(a.t===b.t)V.push([a.t,b[c]-a[c]*k]);
    const g=V.map(v=>{const W=V.filter(w=>Math.abs(w[1]-v[1])<2.5);return {n:new Set(W.map(w=>w[0])).size,d:v[1],W};}).sort((x,y)=>y.n-x.n),m=g[0];if(!m||m.n<3)return null;
    const r=g.find(x=>Math.abs(x.d-m.d)>5);if(r&&r.n>m.n*.6)return null;   // dos encajes posibles: decide el usuario
    const D=m.W.map(w=>w[1]).sort((x,y)=>x-y);return {d:D[D.length>>1],n:m.n,e:[...new Set(m.W.map(w=>w[0]))]};};
  const X=uno('x','y'),Y=uno('y','x');return X&&Y?{dx:X.d,dy:Y.d,n:X.n+Y.n,e:[...X.e.slice(0,2),...Y.e.slice(0,2)].join(', ')}:null;}
async function movSave(){const M=T.mv;if(!M)return;const c=v=>q5(cl(v));for(const r of M.L)r.polys=r.polys.map(P=>P.map(q=>({x:c(q.x+M.dx),y:c(q.y+M.dy)})));S.plan.regions=[...(S.plan.regions||[]),...M.L];await savePlan(S.plan);setMode('ver');redrawAll();toast(`${M.L.length} zona(s) copiadas`);}
async function cutZone(a,b){const p=S.plan,r=p.regions.find(x=>x.id===T.r?.id);if(!r)return;const side=s=>r.polys.map(P=>clip(P,a,b,s)).filter(P=>P.length>2&&polyAreaPt(P)>1e-3),A=side(1),B=side(-1);
  if(!A.length||!B.length){toast('La línea no cruza la zona');return;}
  const n=await ask('Nombre de la parte nueva',`«${r.name}» se divide en dos: esta será la segunda`,r.name+' B');if(!n?.trim())return;
  const x={...clone(r),id:uid(),name:n.trim(),cod:'',polys:B,pl:1};delete x.of;delete x.uta;r.polys=A;p.regions.push(x);
  const os=recs('ord').filter(o=>vivo(o)&&o.z.some(z=>z.p===p.id&&z.r===r.id)),ops=[];
  if(os.length&&confirm(`«${r.name}» está en ${os.map(o=>o.cod).join(', ')}. ¿Añadir también «${x.name}» a esas órdenes? Las cantidades no se reparten: revísalas.`))for(const o0 of os){const o=clone(o0);o.z.push({p:p.id,r:x.id,nm:x.name,q:null,h:null,est:'pen'});hist(o,o0);ops.push({s:'pln',v:o});}
  const rp=await reparte(recs('ord').filter(o=>o.z.some(z=>z.p===p.id&&z.r===r.id)).map(o=>ops.find(q=>q.v.id===o.id)?.v||o));ops.push(...rp);
  await savePlan(p,ops);await marcasAlDia(rp);setMode('ver');redrawAll();toast('Zona dividida');}

// barra inferior de la herramienta en uso
function bar(){if(S.mod==='pln'&&VW.v==='sub'&&!S.home){subBar();return;}const b=$('#plBar'),m=S.mode,on=S.mod==='pln'&&(m.startsWith('pl-')||selOn);b.style.display=on&&!VW.over?'flex':'none';if(!on)return;const B=(k,t,c='')=>`<button data-t="${k}" class="${c}">${t}</button>`;
  b.innerHTML=selOn&&m==='ver'?`<b>${SEL.size} zona(s)</b>${B('ord','＋ Orden de trabajo','pri')}${B('uni','Agrupar')}${B('rut','Ruta')}${B('all','Todas')}${B('off','✕')}`
    :m==='pl-edi'?T.r?`<b>${esc(T.r.name)}</b>${B('undo','↶')}${B('delv','Quitar esquina')}${B('ent','✥ Mover entera',T.ent?'on':'')}${(S.plan.regions||[]).filter(r=>r.page===S.page).length>1?B('sue',T.sue?'Suelta':'Con vecinas',T.sue?'':'on'):''}${B('sav','Guardar contorno','pri')}${B('esc','✕')}`:`<b>Toca la zona que quieras ajustar</b>${B('esc','✕')}`
    :m==='pl-mov'?`<b>${T.mv?.L.length||0} zona(s): arrástralas hasta que encajen</b>${B('msv','Dejar aquí','pri')}${B('esc','✕')}`
    :m==='pl-pol'?`<b>${T.pts.length} punto(s)</b>${B('undo','↶')}${B('pol','Cerrar zona','pri')}${B('esc','✕')}`
    :m==='pl-rut'?`<b>${T.pts.length} punto(s) · ${T.pts.filter(p=>p.r).length} parada(s)</b>${B('undo','↶')}${B('rsv','Terminar ruta','pri')}${B('esc','✕')}`:`${m==='pl-cut'?`<b>Dividir ${esc(T.r?.name||'')}</b>`:'<b>Rectángulo</b>'}${B('esc','✕ Salir')}`;}
async function barDo(k){if(k.startsWith('sb'))return subDo(k);const zs=()=>[...SEL].map(i=>({p:S.plan.id,r:i})).filter(zReg);
  if(k==='esc'){if(S.mode==='pl-edi'&&T.H.length&&!confirm('Hay cambios en el contorno sin guardar. ¿Salir y perderlos?'))return;T.H=[];setMode('ver');return;}
  if(k==='sue'){T.sue=!T.sue;bar();toast(T.sue?'Las esquinas se mueven solo en esta zona':'Las esquinas compartidas se mueven en las dos zonas');return;}
  if(k==='ent'){T.ent=!T.ent;bar();toast(T.ent?'Arrastra la zona entera':'Arrastra las esquinas');return;}
  if(k==='undo'){if(S.mode==='pl-edi'){const o=T.H.pop();if(o)revive(o);T.v=null;}else if(S.mode==='pl-rut')T.pts.length=T.H.length?T.H.pop():0;else T.pts.pop();bar();drawMarks();return;}
  if(k==='pol')return endPol();
  if(k==='msv')return movSave();
  if(k==='delv'){const v=T.v;if(!v||!T.r.polys[v.i]?.[v.j]){toast('Toca antes la esquina que quieres quitar');return;}if(T.r.polys[v.i].length<4){toast('Una zona necesita al menos 3 esquinas');return;}T.H.push(foto());const q=T.r.polys[v.i][v.j];if(!T.sue)for(const r of vecinas())r.polys.forEach((P,a)=>{const k=P.findIndex(c=>pxd(c,q)<1.5);if(k>=0&&P.length>3){const N=T.nb[r.id]??=clone(r.polys);N[a].splice(k,1);descruza(N[a]);}});
    T.r.polys[v.i].splice(v.j,1);descruza(T.r.polys[v.i]);T.v=null;drawMarks();return;}
  if(k==='sav'){const n=await edSave();setMode('ver');toast('Contorno guardado'+(n?` · también ${n} zona(s) vecina(s)`:''));return;}
  if(k==='rsv'){if(T.pts.length<2){toast('Dibuja al menos el inicio y el final');return;}const p=T.pts.map(({x,y,r})=>({x:q5(x),y:q5(y),...(r?{r}:{})})),pg=S.page;setMode('ver');
    rutDlg({...newRut(),pts:p,page:pg,par:p.filter(x=>x.r).map(x=>parada({p:S.plan.id,r:x.r}))});return;}
  if(k==='off'){selOn=false;SEL.clear();bar();drawMarks();nav();return;}
  if(k==='all'){const L=(S.plan.regions||[]).filter(r=>r.page===S.page);if(L.every(r=>SEL.has(r.id)))SEL.clear();else L.forEach(r=>SEL.add(r.id));bar();drawMarks();return;}
  if(!SEL.size){toast('Toca en el plano las zonas que quieras');return;}
  if(k==='ord'){const z=zs();selOn=false;SEL.clear();bar();drawMarks();nav();ordDlg(newOrd(z));}
  if(k==='rut'){const z=zs();selOn=false;SEL.clear();bar();drawMarks();nav();rutDlg({...newRut(),par:z.map(q=>parada(q))});}
  if(k==='uni'){const n=await ask('Nombre de la unidad de planificación',`Agrupa ${SEL.size} zona(s) que se ejecutan como una misma actuación`,'');if(!n?.trim())return;await put({id:uid(),k:'uni',planId:S.plan.id,n:n.trim(),z:zs()});selOn=false;SEL.clear();bar();drawMarks();nav();toast(`Unidad «${n.trim()}» creada: sale al elegir las zonas de una orden`);}}
const q5=v=>Math.round(v*1e5)/1e5;

/* ---------- Capas del plano ---------- */
const lay={col:'cat',act:true,rut:true,rec:false,av:true,day:'',...JSON.parse(localStorage.getItem('plLay')||'{}'),day:''};
const layS=()=>localStorage.setItem('plLay',JSON.stringify(lay));
const enDia=(o,s)=>!s||o.ini&&o.fin&&o.ini<=s&&s<=o.fin||o.rini&&o.rini<=s&&s<=(o.rfin||(vivo(o)?today():o.rini));
function zInfo(r){const k=S.plan.id+'|'+r.id,L=recs('ord').filter(o=>o.est!=='can'&&enDia(o,lay.day)).map(o=>[o,o.z.find(z=>zk(z)===k)]).filter(x=>x[1]).sort((a,b)=>(vivo(b[0])-vivo(a[0]))||((a[0].ini||'9')<(b[0].ini||'9')?-1:1));
  let c='#64748b';if(L.length){const a=L.find(x=>x[1].est!=='hec')||L[0];
    if(lay.col==='est'){const e=L.map(x=>x[0].est==='blo'?'blo':x[1].est||'pen');c=ZE[e.includes('blo')?'blo':e.every(x=>x==='hec')?'hec':e.includes('eje')||e.includes('hec')?'eje':'pen'][1];}
    else if(lay.col==='emp')c=emp(a[0].asg?.[0]?.e)?.c||'#94a3b8';else c=cat(a[0].cat).c;}
  if(lay.col==='tip'){let h=0;for(const ch of r.esp||'')h=(h*31+ch.charCodeAt(0))>>>0;c=r.esp?PCOLORS[h%PCOLORS.length]:'#94a3b8';}
  return {L,c};}
const label=(x,y,t,c,sz=13)=>{const e=el('text',{x,y,'text-anchor':'middle','font-size':sz,'font-weight':700,fill:c,stroke:'#fff','stroke-width':3.5,'paint-order':'stroke','pointer-events':'none'});e.textContent=t;return e;};
function draw(W,H,A){if(!S.plan)return;if(VW.v==='sub')return drawSub(W,H,A);const mode=S.mode;
  for(const r of (S.plan.regions||[])){if(r.page!==S.page||(mode==='pl-edi'&&r.id===T.r?.id))continue;const {L,c}=zInfo(r),s=SEL.has(r.id),g=el('g',{class:'mk plz'}),PS=mode==='pl-edi'&&T.nb?.[r.id]||r.polys;
    PS.forEach(P=>g.appendChild(el('polygon',{points:A(P),fill:s?'#facc15':c,'fill-opacity':s?.4:L.length||lay.col==='tip'?.24:.18,stroke:s?'#a16207':c,'stroke-width':s?4:2.5,...(L.length?{}:{'stroke-dasharray':'8 5'})})));
    const P=PS[0],B=bbox(P),w=(B[2]-B[0])*W,h=(B[3]-B[1])*H,n=inner(P),tx=w>70?r.name:r.cod||r.name;
    if(w>34&&h>14){const fit=t=>t.length*7>w*1.1?t.slice(0,Math.max(3,Math.floor(w*1.1/7)-1))+'…':t;let y=n.y*H+4;const ex=[];if(lay.act&&L.length&&h>34)ex.push(L.map(x=>cat(x[0].cat).cod).join(' · '));
      if(lay.rec&&h>50){const t=uniqL(L.filter(x=>vivo(x[0])).flatMap(([o])=>(o.asg||[]).map(a=>`${eNm(a.e)} ${nf(a.n)||'?'} op.`)));if(t.length)ex.push(t.join(' · '));}
      y-=ex.length*7;g.appendChild(label(n.x*W,y,fit(tx),'#0f172a'));ex.forEach((t,i)=>g.appendChild(label(n.x*W,y+14*(i+1),fit(t),c,11)));}
    const go=()=>{if(selOn){s?SEL.delete(r.id):SEL.add(r.id);bar();drawMarks();}else zoneDlg(S.plan,r);};
    g._open=go;g.addEventListener('click',ev=>{ev.stopPropagation();if(Date.now()-(S.mkO||0)>700)go();});ov.appendChild(g);}}
const ptOf=z=>{const r=zReg(z);return r?{...inner(r.polys[0]),page:r.page}:null;};
function rutPts(t){const pr=t.par.map(x=>{const q=x.z?.p===S.plan?.id?ptOf(x.z):null;return q&&q.page===S.page?q:null;});
  const line=t.pts?.length&&t.page===S.page&&t.planId===S.plan?.id?t.pts:pr.filter(Boolean);return {pr,line};}
function drawRut(t,W,H,A){const {pr,line}=rutPts(t),c=emp(t.emp)?.c||'#7c3aed',g=el('g',{class:'mk'});if(!line.length)return;
  g.appendChild(el('polyline',{points:A(line),fill:'none',stroke:'#fff','stroke-width':8,'stroke-opacity':.8,'stroke-linejoin':'round'}));g.appendChild(el('polyline',{points:A(line),fill:'none',stroke:c,'stroke-width':4.5,'stroke-dasharray':'12 6','stroke-linejoin':'round'}));
  if(t.pts?.length&&line===t.pts)[[line[0],'INICIO'],[line[line.length-1],'FIN']].forEach(([q,s])=>{g.appendChild(el('circle',{cx:q.x*W,cy:q.y*H,r:7,fill:'#fff',stroke:c,'stroke-width':4}));g.appendChild(label(q.x*W,q.y*H-12,s,c,11));});
  // la parada va donde se tocó al dibujar; si no, en su zona
  t.par.forEach((x,i)=>{const d=line===t.pts?t.pts.find(p=>p.r&&p.r===x.z?.r):null,q=d||pr[i];if(!q)return;const f=parEst(x)==='hec'?'#334155':c;g.appendChild(el('circle',{cx:q.x*W,cy:q.y*H,r:12,fill:f,stroke:'#fff','stroke-width':2.5}));const n=label(q.x*W,q.y*H+4.5,parEst(x)==='hec'?'✓':i+1,'#fff');n.setAttribute('stroke','none');g.appendChild(n);});
  // la ruta se ve, pero el toque llega a la zona que hay debajo; la hoja se abre desde «Rutas»
  g.style.pointerEvents='none';ov.appendChild(g);}
const rutDia=(t,s)=>!s||t.ini&&t.ini<=s&&s<=(t.fin||t.ini);
function drawTop(W,H,A){const O='#ea580c',c=T.cur;if(VW.v==='sub')return;
  if(lay.rut&&!S.mode.startsWith('pl-'))for(const t of recs('rut'))if(rutDia(t,lay.day))drawRut(t,W,H,A);
  if(S.mode==='pl-mov'&&T.mv)for(const r of T.mv.L){const q=r.polys.map(P=>P.map(a=>({x:a.x+T.mv.dx,y:a.y+T.mv.dy})));q.forEach(P=>ov.appendChild(el('polygon',{points:A(P),fill:O,'fill-opacity':.15,stroke:O,'stroke-width':3})));const c=inner(q[0]);ov.appendChild(label(c.x*W,c.y*H,r.name,'#7c2d12'));}
  if(S.mode==='pl-edi'&&T.r){T.r.polys.forEach((P,i)=>{ov.appendChild(el('polygon',{points:A(P),fill:O,'fill-opacity':.15,stroke:O,'stroke-width':3}));P.forEach((q,j)=>{const c=P[(j+1)%P.length];if(!T.ent&&Math.hypot((c.x-q.x)*W,(c.y-q.y)*H)>60)ov.appendChild(el('circle',{cx:(q.x+c.x)/2*W,cy:(q.y+c.y)/2*H,r:5,fill:O,'fill-opacity':.55,stroke:'#fff','stroke-width':1.5}));});if(!T.ent)P.forEach((q,j)=>ov.appendChild(el('circle',{cx:q.x*W,cy:q.y*H,r:10,fill:T.v?.i===i&&T.v.j===j?'#facc15':'#fff',stroke:O,'stroke-width':4})));});}
  if(S.mode==='pl-pol'){const L=[...T.pts,...(c?[c.b]:[])];if(L.length){ov.appendChild(el(L.length>2?'polygon':'polyline',{points:A(L),fill:O,'fill-opacity':.12,stroke:O,'stroke-width':3,'stroke-dasharray':'8 4'}));L.forEach((q,i)=>ov.appendChild(el('circle',{cx:q.x*W,cy:q.y*H,r:i?6:10,fill:'#fff',stroke:O,'stroke-width':3})));}}
  if(S.mode==='pl-rec'&&c){const x=Math.min(c.a.x,c.b.x),y=Math.min(c.a.y,c.b.y);ov.appendChild(el('rect',{x:x*W,y:y*H,width:Math.abs(c.a.x-c.b.x)*W,height:Math.abs(c.a.y-c.b.y)*H,fill:O,'fill-opacity':.15,stroke:O,'stroke-width':3}));}
  if(S.mode==='pl-cut'&&c)ov.appendChild(el('polyline',{points:A([c.a,c.b]),fill:'none',stroke:'#dc2626','stroke-width':3,'stroke-dasharray':'8 4'}));
  if(S.mode==='pl-rut'){const L=[...T.pts,...(c?c.pts:[])];if(L.length)ov.appendChild(el('polyline',{points:A(L),fill:'none',stroke:'#7c3aed','stroke-width':4.5,'stroke-dasharray':'12 6'}));let n=0;T.pts.forEach((q,i)=>{if(q.r||!i||i===T.pts.length-1)ov.appendChild(el('circle',{cx:q.x*W,cy:q.y*H,r:q.r?12:7,fill:q.r?'#7c3aed':'#fff',stroke:q.r?'#fff':'#7c3aed','stroke-width':3}));if(q.r){const t=label(q.x*W,q.y*H+4.5,++n,'#fff');t.setAttribute('stroke','none');ov.appendChild(t);}});}}
// en Seguimiento solo se ven, sin poder tocarlas, las zonas de la orden en curso
function drawSeg(W,H,A){const o=S.mod==='seg'&&act();if(!o)return;for(const z of o.z){const r=z.p===S.plan?.id&&zReg(z);if(!r||r.page!==S.page)continue;const g=el('g',{'pointer-events':'none'}),c=z.est==='hec'?'#16a34a':cat(o.cat).c;r.polys.forEach(P=>g.appendChild(el('polygon',{points:A(P),fill:c,'fill-opacity':.05,stroke:c,'stroke-width':2.5,'stroke-dasharray':'10 6'})));const n=bbox(r.polys[0]);g.appendChild(label((n[0]+n[2])/2*W,n[1]*H+14,(z.est==='hec'?'✓ ':'')+r.name,c,12));ov.appendChild(g);}}
const redrawAll=()=>{drawMarks();if(VW.over||VW.v==='sub')view();};

/* ---------- Ficha de la orden de trabajo ---------- */
async function ordDlg(o0){if(!o0)return;await fresh();const o=clone(o0),nuevo=!R.has(o.id),d=win('','plw'),t=nuevo?real(o):real(R.get(o.id));for(const k of ['z','asg','dep','lk','hist','mat'])o[k]??=[];
  let durK='dur';   // qué manda: la duración o la fecha de fin
  const hd=()=>d.querySelector('.dh span').textContent=`${nuevo?'Nueva orden':'Orden'} ${o.cod}`;
  let mas=false;   // «Más datos» se queda como esté al rehacer la ficha
  const masT=()=>[o.dep.length&&`depende de ${o.dep.length}`,+o.prio!==2&&'prioridad '+(PRIO[o.prio]||''),o.enc&&'encargado '+o.enc,o.z.some(z=>z.h!=null)&&'horas por zona',o.asg.some(a=>a.ini||a.fin)&&'periodos',o.hp!=null&&'horas a mano',(o.rini||o.rfin)&&'fechas reales',o.lk.length&&`${o.lk.length} vínculo(s)`,o.obs&&'observaciones'].filter(Boolean).join(' · ');
  const asr=(a,i)=>`<tr><td>${sel(`asg.${i}.e`,empL(a.e),a.e)}</td><td>${num(`asg.${i}.n`,a.n,'placeholder="nº"')}</td><td>${num(`asg.${i}.h`,a.h)}</td><td class="n" data-o="ah${i}"></td><td><button data-b="adel" data-i="${i}">✕</button></td></tr>`;
  const body=()=>{hd();const sc=d.body.scrollTop,C=cfg();
    d.body.innerHTML=`<div class="two">${lab('Categoría',sel('cat',C.cats.map(c=>[c.id,c.n]).concat(C.cats.some(c=>c.id===o.cat)?[]:[[o.cat,'(categoría borrada)']]),o.cat))}${lab('Estado',sel('est',Object.entries(EST).filter(([k])=>k!=='can'||o.est==='can').map(([k,v])=>[k,v[0]]),o.est))}</div>
    ${lab('Descripción',inp('des',o.des,'placeholder="Ej.: Montaje de tuberías de clima"'))}
    <div data-o="blo" style="${o.est==='blo'?'':'display:none'}" class="two">${lab('Por qué está parada',sel('bq.mot',motL(o.bq?.mot),o.bq?.mot))}${lab('Detalle',inp('bq.obs',o.bq?.obs))}</div>
    <fieldset><legend>Zonas y cantidades</legend>
      ${o.z.length?`<div class="tw"><table class="plt"><tr><th>Zona</th><th>Previsto (${esc(o.ud)})</th><th>Estado</th><th class="n">Ejecutado</th><th></th></tr>${o.z.map((z,i)=>{const c=t.z.get(zk(z))||{};return `<tr><td>${esc(zNm(z))}</td><td>${num(`z.${i}.q`,z.q)}</td><td>${sel(`z.${i}.est`,Object.entries(ZE).map(([k,v])=>[k,v[0]]),z.est)}</td><td class="n">${qt(c.q??null,o.ud)}</td><td><button data-b="zdel" data-i="${i}">✕</button></td></tr>`;}).join('')}</table></div>`:'<p class="meta">Todavía sin zonas.</p>'}
      <div class="inrow" style="align-items:center"><button data-b="zadd">＋ Elegir zonas</button><label style="flex-direction:row;align-items:center;gap:6px">Unidad ${sel('ud',UDP.map(u=>[u,u]),o.ud)}</label>${o.z.length&&o.ud!=='h'?'<button data-b="med0">Traer de Medición</button>':''}</div>${o.qm?`<div class="meta" data-o="qm">Traído de Medición el ${fday(o.qm.f)}: ${esc(o.qm.des.split(' + ').map(pD).join(' + '))}. ${vivo(o)&&mqTx(o)?`<b class="venc">La medición ha cambiado: ${esc(mqTx(o))}. Pulsa «Traer de Medición».</b>`:'Si la medición cambia, te avisa aquí y en la lista.'}</div>`:''}<div class="meta" data-o="qt"></div>
      ${t.sin?`<div class="meta venc">${o.ud==='ud'?`${t.sin} avance(s) no tocan ninguna unidad contada: cuenta antes los equipos en Medición › Equipamiento y vuelve a pintarlos.`:o.ud==='m²'?`${t.sin} avance(s) no pisan ningún conducto medido: mídelo antes en Medición › Conducto y vuelve a pintarlos.`:`${t.sin} avance(s) sin medir: la página no está calibrada. No se cuentan como 0.`}</div>`:''}${t.otra?`<div class="meta venc">Hay ${fnum(t.otra)} ${esc(o.ud)} registrados por ${porPlano(o)?'el parte diario':'el plano'}: no se suman, para no contar dos veces.</div>`:''}${(t.z.get('')?.q)?`<div class="meta">${qt(t.z.get('').q,o.ud)} no están repartidos entre las zonas de la orden (fuera de ellas o apuntados a toda la orden).</div>`:''}</fieldset>
    <fieldset><legend>Cuándo y quién</legend><div class="two">${lab('Inicio',dat('ini',o.ini))}${lab('Duración (días laborables)',num('dur',o.dur))}</div><div class="meta" data-o="wd"></div>
      ${o.asg.length?`<div class="tw"><table class="plt"><tr><th>Empresa</th><th>Operarios</th><th>Horas/día</th><th class="n">Horas</th><th></th></tr>${o.asg.map(asr).join('')}</table></div>`:''}
      <div><button data-b="aadd">＋ Empresa</button></div></fieldset>
    <fieldset><legend>Material${matF(o).length?` · <span class="venc">${matF(o).length} sin tener</span>`:''}</legend>${o.mat.map((m,i)=>`<button class="plo" data-b="med" data-i="${i}"><span><b>${esc(m.des)}</b> ${matQ(m)}<small>${esc([m.prov,m.rec?'recibido '+fday(m.rec):m.prev?'llega el '+fday(m.prev):'',m.ubi&&'está en '+m.ubi].filter(Boolean).join(' · ')||'Sin datos de entrega')}</small></span>${bad(matE(m))}</button>`).join('')||'<div class="meta">Apunta aquí lo que hay que tener en obra antes de empezar: se avisa si no llega a tiempo.</div>'}<div><button data-b="madd">＋ Material</button></div></fieldset>
    ${nuevo?'':`<div class="plk">${[['Ejecutado',t.q==null&&qPrev(o)==null?'—':`${qt(t.q,o.ud)} de ${qt(qPrev(o),o.ud)}`],['Horas reales',t.h==null&&hPrev(o)==null?'—':`${ht(t.h)} de ${ht(hPrev(o))}`]].map(x=>`<div><small>${x[0]}</small><b>${x[1]}</b></div>`).join('')}<button data-b="par">Partes y horas (${diasOf(o).length})</button><button data-b="mks">Marcas de Seguimiento (${t.n})</button></div>`}
    <details class="omas" ${mas?'open':''}><summary><b>Más datos</b> <small class="meta">${esc(masT()||'código, fin, prioridad, dependencias, horas, fechas reales, observaciones…')}</small></summary>
    <div class="three e">${lab('Código',inp('cod',o.cod))}${lab('Fin previsto',dat('fin',o.fin))}${lab('Prioridad',sel('prio',Object.entries(PRIO),o.prio))}</div>
    <div class="two">${lab('Encargado',inp('enc',o.enc,'list="dlEnc2"'))}<label data-o="mq">Lo ejecutado se mide…${sel('mq',[[MQ[o.ud]||'plano',o.ud==='ud'?'pintando los equipos contados en Medición':o.ud==='m²'?'pintando el conducto medido en Medición':'pintando el avance en el plano'],['parte','escribiéndolo en el parte diario']],porPlano(o)?MQ[o.ud]:'parte',MQ[o.ud]?'':'disabled')}</label></div>${dl('dlEnc2',encs())}
      <div class="meta"><b>Depende de:</b> ${o.dep.map(i=>esc(R.get(i)?R.get(i).cod+' '+(R.get(i).des||cat(R.get(i).cat).n):'(orden borrada)')).join(' · ')||'—'} <button data-b="dep">Elegir</button></div>
    <fieldset><legend>Horas</legend><div class="two">${lab('Horas previstas',num('hp',o.hp,'placeholder="se calculan solas"'))}<div class="meta" data-o="hp" style="align-self:end"></div></div><div class="meta"><b>Horas asignadas en partes:</b> ${ht(t.a)}</div>
      ${o.z.length?`<p class="meta">Las horas de cada zona salen solas de las de la orden, según su cantidad. Escribe solo si quieres otro reparto.</p><div class="tw"><table class="plt"><tr><th>Zona</th><th>Horas previstas</th><th class="n">Horas reales</th></tr>${o.z.map((z,i)=>`<tr><td>${esc(zNm(z))}</td><td>${num(`z.${i}.h`,z.h)}</td><td class="n">${ht((t.z.get(zk(z))||{}).h??null)}</td></tr>`).join('')}</table></div>`:''}
      ${o.asg.length?`<div class="tw"><table class="plt"><tr><th>Empresa solo en un periodo</th><th>Desde</th><th>Hasta</th></tr>${o.asg.map((a,i)=>`<tr><td>${esc(a.e?eNm(a.e):'Sin elegir')}</td><td>${dat(`asg.${i}.ini`,a.ini)}</td><td>${dat(`asg.${i}.fin`,a.fin)}</td></tr>`).join('')}</table></div>`:''}</fieldset>
    <div class="two">${lab('Inicio real',dat('rini',o.rini))}${lab('Fin real',dat('rfin',o.rfin))}</div>${o.b0?`<div class="meta"><b>Plazo inicial:</b> ${fday(o.b0.ini)} → ${fday(o.b0.fin)}. El retraso se cuenta desde ahí. <button data-b="b0">Dar por bueno el plazo actual</button></div>`:''}${nuevo||o.est==='can'?'':'<div class="meta"><button data-b="anu">Anular la orden</button> Deja de contar, pero se conserva con sus horas.</div>'}
    ${lab('Observaciones',`<textarea data-f="obs" rows="2">${esc(o.obs||'')}</textarea>`)}
    <div class="meta"><b>Vínculos con Medición y Comisionado:</b> ${o.lk.length||'ninguno'} <button data-b="lk">Elegir</button> (solo consulta: no cambia ni duplica nada)</div><div data-o="lk" class="meta"></div>
    ${o.hist.length?`<details><summary>Historial de cambios (${o.hist.length})</summary>${o.hist.slice().reverse().map(h=>`<div class="meta"><b>${fdate(h.t)}</b> ${h.c.map(c=>`${esc(c[0])}: ${esc(c[1])} → ${esc(c[2])}`).join(' · ')}</div>`).join('')}</details>`:''}</details>`;
    d.querySelector('.omas').ontoggle=e=>{mas=e.target.open;};
    d.foot.innerHTML=nuevo?`<button data-a="x">Cancelar</button><button class="pri" data-b="save">Guardar</button>`:`<button class="dan" data-b="del">Eliminar</button><button data-b="dup">⧉ Duplicar</button><button data-b="ver">Ver en el plano</button><span style="flex:1"></span><button data-b="exe" style="background:#1e3a8a;color:#fff">▶ Ejecutar en Seguimiento</button><button class="pri" data-b="save">Guardar</button>`;
    out();lks();d.body.scrollTop=sc;};
  const O=k=>d.querySelector(`[data-o="${k}"]`);
  const lks=async()=>{if(!o.lk.length)return;const L=(await allMarks()).filter(m=>o.lk.includes(m.id)),f=o.lk.length-L.length;if(O('lk'))O('lk').innerHTML=L.map(m=>m.mod==='cx'?`${esc(m.name||'equipo nº '+m.n)}: ${CXST[cxSt(m)].n}`:`${esc(lbl(m))} ${esc(pD(m.partida))}: medido ${qt(m.cant,m.ud)}, ejecutado ${qt(ejecOf(m),m.ud)}`).join('<br>')+(f?`<br>${f} ya no existe(n).`:'');};
  const out=()=>{o.asg.forEach((a,i)=>{if(O('ah'+i))O('ah'+i).textContent=ht(asgT(o,a));});O('qt').innerHTML=(q=>`<b>Total previsto:</b> ${qt(q,o.ud)}${o.z.some(z=>z.q==null)?` · ${o.z.filter(z=>z.q==null).length} zona(s) sin cantidad`:''}`)(qPrev(o));
    const c=hPrev({...o,hp:null}),mal=hzMal(o),hz=hzDe(o);o.z.forEach((z,i)=>{const n=d.querySelector(`[data-f="z.${i}.h"]`);if(n)n.placeholder=(v=>v!=null&&z.h==null?nf(v)+' (sola)':'')(hz.get(zk(z)));});O('hp').innerHTML=(o.hp!=null?`A mano. Calculadas: ${ht(c)}`:`<b>${ht(c)}</b> = operarios × horas × días laborables`)+(mal!=null?`<br><span class="venc">A mano en las zonas: ${ht(mal)}. No cuadra: borra la casilla y se calcula sola.</span>`:'');
    O('wd').innerHTML=o.ini&&o.fin?`Hasta el <b>${fday(o.fin)}</b> · ${wdays(o.ini,o.fin,calO(o))} día(s) laborable(s)${isWD(o.ini,calO(o))?'':` · <span class="venc">empieza en no laborable: cuenta desde el ${fday(nextWD(o.ini,calO(o)))}</span>`}`:'Pon el inicio y la duración.';
    O('blo').style.display=o.est==='blo'?'':'none';};
  const setI=(f,v)=>{const i=d.querySelector(`[data-f="${f}"]`);if(i)i.value=v??'';},abre=i=>{const q=i?.closest('details');if(q)q.open=mas=true;},verF=f=>{const i=d.querySelector(`[data-f="${f}"]`);abre(i);i?.scrollIntoView({block:'center'});};
  let err=null;
  const read=i=>{const f=i.dataset.f;if(!f)return;let v=i.value.trim?.()??i.value;const nm=/(^|\.)(q|h|n|dur|hp|prio)$/.test(f);if(nm){v=parseNum(v);if(Number.isNaN(v)||v<0){err=i.closest('label')?.firstChild?.textContent||'Ese dato';i.style.borderColor='#dc2626';abre(i);return;}i.style.borderColor='';}
    const K=f.split('.');let t=o;for(const k of K.slice(0,-1))t=t[k]??=(k==='bq'?{}:[]);t[K[K.length-1]]=v;};
  d.addEventListener('change',e=>{const i=e.target,f=i.dataset.f;if(!f)return;err=null;read(i);if(err){nErr(err);return;}
    if(f==='dur'&&o.dur!=null&&!(o.dur>0&&o.dur<=1000)){alert(o.dur>1000?'Una orden no puede durar más de 1.000 días laborables.':'La duración tiene que ser de 1 día o más.');o.dur=o.ini&&o.fin?wdays(o.ini,o.fin,calO(o))||null:null;setI('dur',o.dur==null?'':nf(o.dur));return;}
    if(f==='ini'||f==='dur'){if(o.ini&&o.dur>0){o.fin=finOf(o.ini,o.dur,calO(o));setI('fin',o.fin);}else if(f==='ini'&&o.ini&&o.fin){o.dur=wdays(o.ini,o.fin,calO(o))||null;setI('dur',nf(o.dur));}}
    if(f==='fin'&&o.ini&&o.fin){if(o.fin<o.ini){alert('El fin no puede ser anterior al inicio.');o.fin=finOf(o.ini,o.dur||1,calO(o));setI('fin',o.fin);}else{o.dur=wdays(o.ini,o.fin,calO(o))||null;setI('dur',nf(o.dur));}}
    if(o.qm&&/^z\.\d+\.q$/.test(f)){delete o.qm;O('qm')?.remove();}   // cambiada a mano: ya no es lo medido
    if(f==='cod')hd();if(f==='ud'){delete o.qm;o.mq=o.ud==='m²'&&esAis(o)?'parte':MQ[o.ud]||'parte';body();return;}   // si se puede pintar, cuenta lo pintado
    if(/^z\.\d+\.est$/.test(f)){autoEst(o);setI('est',o.est);setI('rfin',o.rfin);if(o.z.some(z=>z.est!=='pen')&&!o.rini&&dates(o)){o.rini=today();setI('rini',o.rini);}}
    if(f==='est'&&o.est==='hec'&&o.z.some(z=>z.est!=='hec')){if(confirm('¿Marcar también todas sus zonas como terminadas?')){o.z.forEach(z=>z.est='hec');o.rfin=o.rfin||maxReal(o)||today();body();return;}autoEst(o);setI('est',o.est);}
    out();});
  const save=async()=>{err=null;d.querySelectorAll('[data-f]').forEach(read);if(err){nErr(err);return false;}
    if(!o.cod){verF('cod');alert('Pon un código a la orden.');return false;}const mv=!['pla','can'].includes(o.est);if(mv&&!dates(o)){alert('Para pasar de «Pendiente» hacen falta la fecha de inicio y la duración.');return false;}
    if(mv&&!o.z.length){alert('Para pasar de «Pendiente» hace falta al menos una zona.');return false;}if(o.est==='blo'&&!o.bq?.mot){alert('Indica por qué está parada.');return false;}if(o.est!=='blo')o.bq=o.bq?.mot?{...o.bq,fin:o.bq.fin||today()}:null;
    {const f=['ini','fin','rini','rfin'].find(k=>feMal(o[k]));if(f){verF(f);alert(feTx(o[f]));return false;}const a=(o.asg||[]).find(a=>feMal(a.ini)||feMal(a.fin));if(a){alert(feTx(feMal(a.ini)?a.ini:a.fin));return false;}}
    if(o.rini&&o.rfin&&o.rfin<o.rini){verF('rini');alert('El fin real no puede ser anterior al inicio real.');return false;}
    const x=recs('ord').find(q=>q.id!==o.id&&fold(q.cod)===fold(o.cod)&&obraOf(q.planId)===obraOf(o.planId));if(x){verF('cod');alert(`El código ${o.cod} ya existe en esta obra (${x.des||cat(x.cat).n}).`);return false;}
    localStorage.setItem('plCat',o.cat);await saveOrd(o);return true;};
  d.addEventListener('click',async e=>{const b=e.target.closest('[data-b]');if(!b)return;const k=b.dataset.b,i=+b.dataset.i;err=null;d.querySelectorAll('[data-f]').forEach(read);
    if(k==='zadd'){const L=await pickZ(o.z);if(L){const m=new Map(o.z.map(z=>[zk(z),z]));o.z=L.map(z=>m.get(zk(z))||{p:z.p,r:z.r,nm:zNm(z),q:null,h:null,est:'pen'});delete o.qm;body();}}
    if(k==='med0'&&await medPide(o))body();
    if(k==='zdel'){const c=t.z.get(zk(o.z[i]));if(c&&!confirm('Esta zona ya tiene horas o cantidades registradas. Siguen contando en la orden, pero sin zona a la vista. ¿Quitarla?'))return;o.z.splice(i,1);body();}
    if(k==='aadd'){let x=null;if(!empsOb().length)x=await newEmp();o.asg.push({id:uid(),e:x?.id||'',n:null,h:calC().h,ini:'',fin:''});body();}
    if(k==='adel'){o.asg.splice(i,1);body();}
    if(k==='madd'||k==='med'){const m=await matDlg(k==='med'?o.mat[i]:null,o);if(m){if(m==='del')o.mat.splice(i,1);else if(k==='med')o.mat[i]=m;else o.mat.push(m);body();}}
    if(k==='dep'){const cyc=(a,g=new Set())=>a===o.id||(!g.has(a)&&(g.add(a),(R.get(a)?.dep||[]).some(x=>cyc(x,g)))),L=recs('ord').filter(x=>x.id!==o.id&&!cyc(x.id)&&obraOf(x.planId)===obraOf(o.planId)).sort((a,b)=>cmpN(a.cod,b.cod));
      const v=await pick('Empieza cuando acaben…',[['Órdenes de la obra',L.map(x=>[x.id,x.cod+' '+(x.des||cat(x.cat).n),`${fc(x.ini)} → ${fc(x.fin)}`])]],o.dep);if(v){o.dep=v;body();const f=v.map(x=>R.get(x)?.rfin||R.get(x)?.fin).filter(Boolean).sort().pop();if(f&&o.ini&&o.ini<=f&&confirm(`La dependencia acaba el ${fday(f)}. ¿Mover el inicio al ${fday(nextWD(addD(f,1),calO(o)))}?`)){o.ini=nextWD(addD(f,1),calO(o));o.fin=finOf(o.ini,o.dur||wdays(o.ini,o.fin,calO(o))||1);body();}}}
    if(k==='lk'){const ps=new Set(o.z.map(z=>z.p)),A=(await allMarks()).filter(m=>ps.has(m.planId)&&(m.mod==='med'||m.mod==='cx')),inz=m=>o.z.some(z=>z.p===m.planId&&zReg(z)?.page===m.page&&m.x!=null&&zReg(z).polys.some(P=>inPoly(P,m.x,m.y))),it=m=>[m.id,m.mod==='cx'?''+(m.name||'equipo nº '+m.n):`${lbl(m)} ${pD(m.partida)||m.name||''}`,[m.cant!=null?fnum(m.cant)+' '+m.ud:'',m.zona].filter(Boolean).join(' · ')];
      const v=await pick('Mediciones y equipos de esta orden',[['Dentro de sus zonas',A.filter(inz).map(it)],['En el resto del plano',A.filter(m=>!inz(m)).map(it)]].filter(g=>g[1].length),o.lk);if(v){o.lk=v;body();}}
    if(k==='del'){const n=diasOf(o).length;if(!confirm(`¿Eliminar la orden ${o.cod}?${n?`\n\nTiene ${n} parte(s) con horas: también se borran.`:''}${t.n?`\n\nSus ${t.n} marca(s) de Seguimiento NO se borran: se quedan sin orden.`:''}`))return;
      const ms=(await allMarks()).filter(m=>m.ot===o.id).map(m=>({s:'marks',v:{...m,ot:null,otq:null}})),dp=recs('ord').filter(x=>x.dep?.includes(o.id)).map(x=>({s:'pln',v:{...x,dep:x.dep.filter(y=>y!==o.id)}})),rt=recs('rut').filter(x=>x.par.some(p=>p.ots?.includes(o.id))).map(x=>({s:'pln',v:{...x,par:x.par.map(p=>({...p,ots:(p.ots||[]).filter(y=>y!==o.id)}))}}));
      await dbBatch([...diasOf(o).map(x=>({s:'pln',del:x.id})),...ms,...dp,...rt,{s:'pln',del:o.id}]);if(actId()===o.id)setAct('');if(ms.length&&S.plan)S.marks=await dbByPlan(S.plan.id);d.close();redrawAll();toast('Orden eliminada (↶ la recupera)');}
    if(k==='dup'){const n={...clone(o),id:uid(),cod:nextCod(),est:'pla',rini:'',rfin:'',b0:null,hist:[],lk:[],bq:null,created:Date.now()};n.z.forEach(z=>z.est='pen');n.asg.forEach(a=>a.id=uid());d.close();ordDlg(n);toast('Copia sin guardar: cámbiala y guarda');}
    if(k==='anu'){if(!confirm(`¿Anular ${o.cod}? Deja de contar en avisos, horas y resúmenes. No se borra: puedes volver a ponerla en «Pendiente».`))return;o.est='can';body();toast('Anulada: pulsa Guardar');return;}
    if(k==='b0'){if(!confirm(`El retraso de ${o.cod} dejará de contarse desde el ${fday(o.b0.fin)}. Úsalo si aquella fecha solo era un borrador. Queda en el historial. ¿Seguir?`))return;o.b0=null;body();return;}
    if(k==='save'&&await save()){d.close();redrawAll();toast(`Orden ${o.cod} guardada`);}
    if(k==='par'&&await save()){d.close();partes({o:o.id});}
    if(k==='mks'){const L=(await allMarks()).filter(m=>m.ot===o.id);d.close();actMenu(`Seguimiento de ${o.cod}`,L.map(m=>({t:`${lbl(m)} ${m.name||''} · ${fday(iso(new Date(m.created)))}${m.medido!=null?' · '+fnum(m.medido)+' ml':''}${m.photos?.length?` · ${m.photos.length}`:''}`,fn:async()=>{setMod('seg');await goMark(m);const x=S.marks.find(q=>q.id===m.id);if(x)openMark(x);}})));}
    if(k==='ver'&&await save()){d.close();await goOrd(o);}
    if(k==='exe'&&await save()){d.close();await exec(R.get(o.id));}});
  body();d.vig(()=>{d.querySelectorAll('[data-f]').forEach(read);return JSON.stringify(o);});d.showModal();d.body.scrollTop=0;}
const newMat=()=>({id:uid(),des:'',prov:'',q:null,ud:'ud',ped:'',prev:'',rec:'',qr:null,ubi:'',obs:''});
function matDlg(m0,o){return new Promise(res=>{const m=clone(m0||newMat()),d=win(`Material de ${esc(o.cod)}`),all=recs('ord').flatMap(x=>x.mat||[]);let v=null;
  d.body.innerHTML=`${lab('Qué es',inp('des',m.des,'list="dlMt" placeholder="Ej.: RCC05 a RCC08"'))}<div class="two">${lab('Cantidad necesaria',num('q',m.q))}${lab('Unidad',sel('ud',UDP.map(u=>[u,u]),m.ud))}</div>${lab('Proveedor',inp('prov',m.prov,'list="dlPv"'))}
    <div class="two">${lab('Pedido el',dat('ped',m.ped))}${lab('Entrega prevista',dat('prev',m.prev))}</div>${m.prev0?`<div class="meta">Primera fecha prometida: ${fday(m.prev0)}. El retraso se cuenta desde ella.</div>`:''}
    <fieldset><legend>Al llegar a obra</legend><div class="two">${lab('Recibido el',dat('rec',m.rec))}${lab('Cantidad válida (contada)',num('qr',m.qr,'placeholder="sin golpes y la que es"'))}</div>${lab('Dónde está',inp('ubi',m.ubi,'list="dlUb" placeholder="Ej.: almacén P00, estantería 3"'))}</fieldset>${lab('Observaciones',`<textarea data-f="obs" rows="2">${esc(m.obs||'')}</textarea>`)}${dl('dlMt',uniqL(all.map(x=>x.des)))}${dl('dlPv',uniqL(all.map(x=>x.prov)))}${dl('dlUb',uniqL(all.map(x=>x.ubi)))}`;
  d.foot.innerHTML=`${m0?'<button class="dan" data-b="del">Quitar</button>':''}<span style="flex:1"></span><button data-a="x">Cancelar</button><button class="pri" data-b="ok">Aceptar</button>`;
  d.addEventListener('click',e=>{const b=e.target.closest('[data-b]')?.dataset.b;if(!b)return;e.stopPropagation();if(b==='del'){if(!confirm(`¿Quitar «${m.des}» de ${o.cod}?`))return;v='del';d.close();return;}
    let er='';d.querySelectorAll('[data-f]').forEach(i=>{let x=i.value.trim();if(['q','qr'].includes(i.dataset.f)){x=parseNum(x);if(Number.isNaN(x)||x<0)er=i.closest('label').firstChild.textContent;}m[i.dataset.f]=x;});if(er)return nErr(er);
    if(!m.des){alert('Indica qué material es.');return;}if(m.qr!=null&&!m.rec){alert('Has puesto la cantidad recibida, pero no la fecha en que llegó.');return;}if(m.rec&&m.rec>today()){alert('La fecha de recepción no puede ser futura: usa «Entrega prevista».');return;}
    if(m.prev&&m.ped&&m.prev<m.ped){alert('La entrega no puede ser anterior al pedido.');return;}if(m.rec&&m.qr==null&&m.q!=null&&!confirm('Has puesto la fecha de llegada, pero no la cantidad contada. Hasta que se cuente seguirá saliendo en los avisos. ¿Guardar así?'))return;
    // la primera fecha prometida no se pierde al cambiarla: es la que mide el retraso del proveedor
    if(m0?.prev&&m.prev!==m0.prev&&!m.prev0)m.prev0=m0.prev;if(m.prev0&&m.prev0===m.prev)delete m.prev0;v=m;d.close();});
  d.vig(()=>[...d.querySelectorAll('[data-f]')].map(i=>i.value.trim()).join('\n'));d.addEventListener('close',()=>res(v));d.showModal();});}
async function matSave(o0,i){const m=await matDlg(i==null?null:o0.mat[i],o0);if(!m)return;const o=clone(R.get(o0.id));o.mat??=[];if(m==='del')o.mat.splice(i,1);else if(i==null)o.mat.push(m);else o.mat[i]=m;await saveOrd(o);view();toast('Material guardado');}
async function goOrd(o){const z=o.z.find(zReg);if(!z){toast('La orden no tiene zonas en el plano');return;}setMod('pln');go('plano');if(S.plan?.id!==z.p||S.home)await openPlan(z.p);const r=zReg(z);if(r.page!==S.page){S.page=r.page;await render();}
  const L=o.z.filter(x=>x.p===z.p&&zReg(x)?.page===r.page),B=bbox(L.flatMap(x=>zReg(x).polys.flat()));viewer.scrollTo({left:(B[0]+B[2])/2*cv.clientWidth-viewer.clientWidth/2,top:(B[1]+B[3])/2*cv.clientHeight-viewer.clientHeight/2});
  SEL=new Set(L.map(x=>x.r));drawMarks();setTimeout(()=>{if(!selOn){SEL.clear();drawMarks();}},2500);}

/* ---------- Seguimiento con una orden: marcas vinculadas, partes ---------- */
const actId=()=>localStorage.getItem('plAct')||'',act=()=>{const o=R.get(actId());return o?.k==='ord'?o:null;};
function setAct(id){if(id)localStorage.setItem('plAct',id);else localStorage.removeItem('plAct');nav();if(S.plan)drawMarks();}
const aqui=o=>o.z.some(z=>z.p===S.plan?.id);
async function exec(o0){if(!o0)return;if(!dates(o0)||!o0.z.length){alert('Antes de ejecutar, la orden necesita zonas y fechas.');return;}
  if(o0.est==='can'){alert('La orden está anulada.');return;}if(o0.est==='blo'&&!confirm(`${o0.cod} está parada (${o0.bq?.mot||'sin motivo'}). ¿Ponerla en marcha?`))return;
  const pend=(o0.dep||[]).map(i=>R.get(i)).filter(x=>x&&vivo(x)),fm=matF(o0);if((pend.length||fm.length)&&!o0.rini&&!confirm(`Antes de empezar ${o0.cod}:${pend.length?`\n\n· Sin terminar: ${pend.map(x=>x.cod+' '+(x.des||cat(x.cat).n)).join(', ')}`:''}${fm.length?`\n\n· Material que no consta en obra: ${fm.map(m=>m.des).join(', ')}`:''}\n\n¿Empezar igualmente?`))return;
  const o=clone(o0);if(['pla','blo'].includes(o.est)){if(o.bq)o.bq.fin=today();o.est='eje';}o.rini=o.rini||today();if(JSON.stringify(o)!==JSON.stringify(o0))await saveOrd(o);
  const z=o.z.find(x=>zReg(x)&&x.p===S.plan?.id)||o.z.find(zReg);if(z&&(S.plan?.id!==z.p||S.home))await openPlan(z.p);setMod('seg');setAct(o.id);toast(`Ejecutando ${o.cod}: lo que marques queda en esta orden`);}
const tag=mod=>{const o=mod==='seg'&&S.mod==='seg'&&act();return o&&aqui(o)?{ot:o.id,ote:o.asg?.[0]?.e||''}:{};};
// reparte los ml de un avance entre las zonas de la orden por las que pasa; lo que cae fuera queda sin zona, no se pierde
function split(m,o=R.get(m.ot),W=S.pw,H=S.ph){return splitZ(m,(o?.z||[]).filter(z=>z.p===m.planId).map(z=>[z.r,zReg(z)]).filter(x=>x[1]?.page===m.page),W,H);}
// L: [[clave, zona del plano]] · reparte m.medido según los metros que caen en cada una
function splitZ(m,L,W=S.pw,H=S.ph){const segPt=(a,b)=>Math.hypot((b.x-a.x)*W,(b.y-a.y)*H),A={};let T0=0;
  // lo repintado (rp) no se reparte: ya está contado en el avance anterior
  for(const [si,s] of m.strokes.entries()){const LT=sum(s.slice(1).map((b,i)=>segPt(s[i],b))),rp=(m.rp||[]).filter(x=>x[0]===si);let u0=0;for(let i=1;i<s.length;i++){const a=s[i-1],b=s[i],l=segPt(a,b);if(!l)continue;const n=Math.min(2000,Math.max(1,Math.ceil(l)));for(let k=0;k<n;k++){const t=(k+.5)/n,f=(u0+t*l)/LT;if(rp.some(x=>f>=x[1]&&f<=x[2]))continue;const x=a.x+t*(b.x-a.x),y=a.y+t*(b.y-a.y),z=L.find(q=>q[1].polys.some(P=>inPoly(P,x,y)))?.[0]||'';A[z]=(A[z]||0)+l/n;T0+=l/n;}u0+=l;}}
  const r=Object.entries(A).map(([k,v])=>({r:k,q:q2(v/T0*m.medido)})).filter(x=>x.q).sort((a,b)=>b.q-a.q);if(r.length)r[0].q=q2(r[0].q+m.medido-sum(r.map(x=>x.q)));return r;}
/* Cantidades previstas desde Medición: por partida y zona de la orden, en la unidad de la orden.
   En ml se toman los metros medidos en el plano (los mismos que cuenta el avance), aunque la partida se certifique en m² */
async function medZonas(o,porNm,MK){const g=new Map(),pdfs=new Map(),ps=new Set(o.z.map(z=>z.p));
  for(const m of (MK||await allMarks()).filter(m=>m.mod==='med'&&ps.has(m.planId))){const L=o.z.filter(z=>z.p===m.planId).map(z=>[zk(z),zReg(z)]).filter(x=>x[1]?.page===m.page);if(!L.length)continue;
    const en=(x,y)=>L.find(q=>q[1].polys.some(P=>inPoly(P,x,y)))?.[0],ls=medUd(m)!=='ml'?null:m.strokes?.length?m.strokes:m.geom==='lin'&&m.pts?.length>1?[m.pts]:null,k=m.partida||(porNm&&m.name?'\u0001'+m.name:''),c=()=>g.get(k)||g.set(k,{z:new Map(),n:0,sin:0,man:0}).get(k),ad=(z,v)=>{if(!z||!v)return;const x=c();x.z.set(z,(x.z.get(z)||0)+v);};
    let q=null;if(o.ud==='ml')q=ls?m.medido??null:m.ud==='ml'?m.cant:m.pieza?null:undefined;else q=m.ud===o.ud?m.cant:undefined;if(q===undefined)continue;
    if(m.cpts?.length&&o.ud==='ud'){let t=0;for(const p of m.cpts){const z0=zU(o.z,m.planId,m.page,p.x,p.y,m.zona),z=z0&&zk(z0);if(z){ad(z,1);t++;}}if(t){c().n++;if(m.cant!=null&&m.cant!==m.cpts.length)c().man++;}continue;}
    // superficies: por la parte que cae en cada zona
    const ps2=ls||m.geom==='cnt'?null:(m.strokes?.length?m.strokes:m.pts?.length?[m.pts]:[]).filter(P=>P.length>2);
    if(ps2?.length){const B=bbox(ps2.flat()),A={};let T=0;for(let i=0;i<60;i++)for(let j=0;j<60;j++){const x=B[0]+(B[2]-B[0])*(i+.5)/60,y=B[1]+(B[3]-B[1])*(j+.5)/60;if(!ps2.some(P=>inPoly(P,x,y)))continue;T++;const z=en(x,y);if(z)A[z]=(A[z]||0)+1;}
      if(T){if(Object.keys(A).length){c().n++;if(q==null)c().sin++;else for(const z in A)ad(z,q*A[z]/T);}continue;}}
    if(!ls){const z=m.x!=null&&en(m.x,m.y);if(!z)continue;c().n++;if(q==null)c().sin++;else ad(z,q);continue;}
    if(q==null){if(ls.some(s=>s.some(p=>en(p.x,p.y)))){c().n++;c().sin++;}continue;}
    let W=S.pw,H=S.ph;if(S.plan?.id!==m.planId||S.page!==m.page)try{const w=m.planId+'|'+m.page;if(!pdfs.has(w)){let d=S.docs.get(m.planId),mio=false;if(!d){d=await loadPdf(await dbGet('plans',m.planId));mio=true;}const v=(await d.getPage(m.page)).getViewport({scale:1});pdfs.set(w,[v.width,v.height]);if(mio)d.destroy?.();}[W,H]=pdfs.get(w);}catch(e){console.warn('cantidades desde Medición',e);c().n++;c().sin++;continue;}
    const r=splitZ({strokes:ls,medido:q},L,W,H).filter(x=>x.r);if(r.length)c().n++;for(const x of r)ad(x.r,x.q);}
  return g;}
/* ¿Sigue valiendo lo que se trajo? Se recalcula con las marcas del plano abierto cada vez que se ven los trabajos:
   al corregir un conteo o llegar una revisión, la orden avisa y se vuelve a traer a mano */
const mCam=new Map(),mqTx=o=>!mCam.get(o.id)?.length?'':mCam.get(o.id).map(x=>`${x.nm}: ${x.a==null?'sin cantidad':nq(x.a,o.ud)} → ${x.b==null?'nada medido':nq(x.b,o.ud)} ${o.ud}`).join('; ');
let mqN=0;
async function medCambia(){const pid=S.plan?.id,n=++mqN;if(!pid||!S.pdf)return false;let c=false;const MK=S.marks,L=recs('ord').filter(o=>vivo(o)&&o.qm&&o.z.length&&o.z.every(z=>z.p===pid));
  for(const o of L){const K=' + '+o.qm.des+' + ',q=new Map();for(const [k,x] of await medZonas(o,true,MK))if(K.includes(' + '+(sinP(k)?nmP(k):k)+' + '))for(const [z,v] of x.z)q.set(z,(q.get(z)||0)+v);
    if(n!==mqN||S.plan?.id!==pid)return false;
    const D=o.z.map(z=>({nm:zNm(z),a:z.qm??z.q,b:q.has(zk(z))?q2(q.get(zk(z))):null})).filter(x=>Math.abs((x.a||0)-(x.b||0))>.011);
    if(JSON.stringify(D)!==JSON.stringify(mCam.get(o.id)||[])){mCam.set(o.id,D);c=true;}}
  return c;}
// cantidades para leer: 1.412,86 m² y 53 ud
const nq=(v,u)=>fnum(v,u==='ud'&&Number.isInteger(v)?0:2),sinP=k=>!k||k[0]==='\u0001',nmP=k=>k?sinP(k)?`${k.slice(1)} (sin partida)`:pD(k)||k:'Sin partida';
async function medPide(o){if(!o.z.length){alert('Elige primero las zonas de la orden.');return false;}const g=await medZonas(o,true),t=x=>q2(sum([...x.z.values()])),L=[...g].filter(([,x])=>x.n).sort((a,b)=>sinP(a[0])-sinP(b[0])||cmpN(a[0],b[0]));
  if(!L.length){alert(`En Medición no hay nada en ${o.ud} dentro de estas zonas. Mídelo o cuéntalo antes, o escribe la cantidad a mano.`);return false;}
  const v=await pick(`Partidas de esta orden (${o.ud})`,[['Medido dentro de sus zonas',L.map(([k,x])=>[k||'(sin)',nmP(k),`${x.z.size?`${nq(t(x),o.ud)} ${o.ud} en ${x.z.size} zona(s)`:'sin cantidad'}${x.sin?` · ${x.sin} marca(s) sin cantidad: no se suman`:''}${x.man?` · ojo: ${x.man} conteo(s) con la cantidad cambiada a mano en su ficha; aquí se cuentan los puntos`:''}`])]],[],'Traer');if(!v?.length)return false;
  const E=L.filter(([k])=>v.includes(k||'(sin)')),q=new Map();for(const [,x] of E)for(const [z,n] of x.z)q.set(z,(q.get(z)||0)+n);for(const [z,n] of q)q.set(z,q2(n));
  if(!q.size){alert('Lo elegido no tiene ninguna cantidad en Medición. No se ha cambiado nada.');return false;}
  const ch=o.z.filter(z=>z.q!=null&&q.has(zk(z))&&Math.abs(z.q-q.get(zk(z)))>.005);
  if(ch.length&&!confirm(`Cambian las cantidades que ya había:\n\n${ch.map(z=>`· ${zNm(z)}: ${nq(z.q,o.ud)} → ${nq(q.get(zk(z)),o.ud)} ${o.ud}`).join('\n')}\n\n¿Cambiarlas?`))return false;
  for(const z of o.z){delete z.qm;if(q.has(zk(z)))z.qm=z.q=q.get(zk(z));}o.qm={des:E.map(([k])=>sinP(k)?nmP(k):k).join(' + '),f:today()};mCam.delete(o.id);
  const s=o.z.filter(z=>!q.has(zk(z))).length,sc=sum(E.map(([,x])=>x.sin));toast(`Traído de Medición: ${nq(q2(sum([...q.values()])),o.ud)} ${o.ud}${s?` · ${s} zona(s) sin nada medido, no se tocan`:''}${sc?` · ${sc} marca(s) sin cantidad`:''}`);return true;}
// si cambian las zonas de una orden o su contorno, lo ya pintado se vuelve a repartir (también en otras páginas y planos)
async function reparte(L){const O=new Map(L.map(o=>[o.id,o])),ops=[],pdfs=new Map();
  for(const m of (await allMarks()).filter(m=>O.has(m.ot)&&m.hl&&m.medido!=null&&m.strokes?.length)){let W=S.pw,H=S.ph;
    if(S.plan?.id!==m.planId||S.page!==m.page)try{if(!pdfs.has(m.planId))pdfs.set(m.planId,S.plan?.id===m.planId&&S.pdf||await loadPdf(await dbGet('plans',m.planId)));const v=(await pdfs.get(m.planId).getPage(m.page)).getViewport({scale:1});W=v.width;H=v.height;}
      catch(e){console.warn('reparto por zonas',e);toast('Un avance de otro plano no se ha podido repartir por zonas: falta su PDF');continue;}
    const q=split(m,O.get(m.ot),W,H);if(JSON.stringify(q)!==JSON.stringify(m.otq||null))ops.push({s:'marks',v:{...m,otq:q},rep:true});}
  for(const [id,p] of pdfs)if(id!==S.plan?.id)try{p.destroy?.();}catch{}
  return ops;}
const marcasAlDia=async ops=>{if(S.plan&&ops.some(o=>o.s==='marks'))S.marks=await dbByPlan(S.plan.id);};
function beforeSave(op){const m=op.v;if(op.s!=='marks'||op.rep||!m.hl&&!m.otq)return;if(!m.ot){if(m.otq)op.v={...m,otq:null};return;}if(m.medido==null||!m.strokes?.length||S.plan?.id!==m.planId||S.page!==m.page||!R.get(m.ot))return;m.otq=split(m);}
function fillMark(m){const L=recs('ord').filter(o=>o.id===m.ot||o.est!=='can'&&o.z.some(z=>z.p===m.planId)).sort((a,b)=>cmpN(a.cod,b.cod)),s=m.mod==='seg'&&(L.length||m.ot);$('#mkOtBox').style.display=s?'':'none';
  $('#mkOt').innerHTML='<option value="">Sin orden (no previsto)</option>'+L.map(o=>`<option value="${esc(o.id)}">${esc(o.cod+' '+(o.des||cat(o.cat).n))}</option>`).join('')+(m.ot&&!R.has(m.ot)?`<option value="${esc(m.ot)}">(orden borrada)</option>`:'');$('#mkOt').value=m.ot||'';
  $('#mkOte').innerHTML=empL(m.ote).map(([k,t])=>`<option value="${esc(k)}">${esc(t)}</option>`).join('');$('#mkOte').value=m.ote||'';$('#mkOtGo').style.display=m.ot&&R.has(m.ot)?'':'none';}
function readMark(m){if(m.mod!=='seg'||$('#mkOtBox').style.display==='none')return;const v=$('#mkOt').value||null;if(v!==(m.ot||null))m.otq=null;if(v||m.ot)m.ot=v;const e=$('#mkOte').value;if(e||m.ote)m.ote=e;}

/* ---------- Parte de una cuadrilla en un día (asignado y real, un solo registro) ---------- */
const dKey=d=>[d.f,d.e,d.o||'',d.o?'':fold(d.des||'')].join('~');
// el mismo parte dos veces: misma fecha, empresa y trabajo, y alguna zona en común (o ninguno de los dos con zona)
const mismo=(a,b)=>{if(dKey(a)!==dKey(b))return false;const A=zsOf(a),K=new Set(zsOf(b).map(zk));return A.length||K.size?A.some(z=>K.has(zk(z))):true;};
const newDia=x=>({id:uid(),k:'dia',planId:x.o?R.get(x.o)?.planId:S.plan?.id,f:today(),e:'',o:'',z:null,zs:[],des:'',n:null,h:null,rn:null,rh:null,q:null,ph:null,pm:'',obs:'',created:Date.now(),...x});
// lo que un parte real cambia en su orden: inicio real y estado de las zonas. fin: true = terminadas, false = se desmarcan
function ordDia(o,x,fin){const K=new Set(zsOf(x).map(zk));if(!o.rini||x.f<o.rini)o.rini=x.f;for(const z of o.z)if(K.has(zk(z))){if(fin)z.est='hec';else if(z.est==='pen'||fin===false&&z.est==='hec')z.est='eje';}
  if(o.est==='pla')o.est='eje';autoEst(o);if(o.est==='hec'&&o.rfin<x.f)o.rfin=x.f;}
function diaDlg(d0,done,sub){const x=clone(d0),nuevo=!R.has(x.id),d=win(nuevo?'Nuevo parte':'Parte de cuadrilla');x.zs=zsOf(x);let fin0=false;
  const toca=o=>x.zs.length&&x.zs.every(z=>o.z.some(q=>zk(q)===zk(z))),ords=()=>recs('ord').filter(o=>o.id===x.o||o.est!=='can'&&mismaOb(o,x.planId)).sort((a,b)=>toca(b)-toca(a)||cmpN(a.cod,b.cod));
  // con una sola orden en marcha para esas zonas y ese día, sale ya elegida (se puede cambiar)
  if(sub&&nuevo&&!x.o){const L=recs('ord').filter(o=>vivo(o)&&o.est!=='blo'&&dates(o)&&toca(o)&&(o.ini<=x.f&&x.f<=o.fin||o.rini&&o.rini<=x.f));if(L.length===1)x.o=L[0].id;}
  const body=()=>{const o=R.get(x.o),qOk=o&&!porPlano(o),zo=o?o.z.filter(z=>x.zs.some(q=>zk(q)===zk(z))):[],fu=o?x.zs.length-zo.length:0;fin0=zo.length>0&&zo.every(z=>z.est==='hec');
    const asig=`<div class="two">${lab('Operarios',num('n',x.n))}${lab('Horas por operario',num('h',x.h))}</div><div class="meta" data-o="a"></div>`;
    d.body.innerHTML=`<div class="two">${lab('Fecha',dat('f',x.f))}${lab('Empresa',sel('e',[...empL(x.e,'Elige…'),['+','＋ Nueva empresa…']],x.e))}</div>
    <div class="two">${lab('Orden de trabajo',sel('o',[['','Trabajo sin orden'],...ords().map(q=>[q.id,(toca(q)?'● ':'')+q.cod+' '+(q.des||cat(q.cat).n)])],x.o))}${o?'':lab('Qué se ha hecho',inp('des',x.des,'list="dlDes" placeholder="Ej.: Tuberías"'))}</div>${dl('dlDes',uniqL([...cfg().cats.map(c=>c.n),...recs('dia').map(q=>q.des)]))}
    ${sub?'':`<fieldset><legend>Asignado (lo que se manda)</legend>${asig}</fieldset>`}
    <fieldset><legend>Real (lo que ha pasado)</legend><div class="two">${lab('Operarios',num('rn',x.rn))}${lab('Horas por operario',num('rh',x.rh))}</div>${hA(x)!=null?'<div><button data-b="cop">= Igual que lo asignado</button></div>':''}<div class="meta" data-o="r"></div>
    ${qOk?lab(`Cantidad ejecutada (${esc(o.ud)})`,num('q',x.q)):o?'<div class="meta">La cantidad de esta orden sale del avance pintado en el plano.</div>':''}</fieldset>
    <fieldset><legend>Horas perdidas</legend><div class="two">${lab('Horas en total',num('ph',x.ph,'placeholder="ninguna"'))}${lab('Motivo',sel('pm',motL(x.pm),x.pm))}</div><div class="meta" data-o="p"></div></fieldset>
    <fieldset><legend>Zonas en las que ha estado (${x.zs.length})</legend>${x.zs.map((z,i)=>`<div class="inrow diz"><span>${esc(zNm(z))}</span>${x.zs.length>1?`<input data-f="zs.${i}.h" value="${nf(z.h)}" inputmode="decimal" placeholder="horas">`:''}<button data-b="zq" data-i="${i}">✕</button></div>`).join('')||`<div class="meta">${o?'Sin zona: cuenta para toda la orden.':'Sin zona: solo cuenta en el total del día.'}</div>`}
      <div><button data-b="zp">＋ Elegir zonas</button> ${x.zs.length>1?'<button data-b="eq">÷ Repartir horas a partes iguales</button>':''}</div><div class="meta" data-o="z"></div>
      ${fu?`<div class="meta venc">${fu} zona(s) no están en ${esc(o.cod)}: contarán como «fuera de la orden».</div>`:''}
      ${zo.length?`<label class="pki"><input type="checkbox" id="diZ" ${fin0?'checked':''}><span>${zo.length>1?`Las ${zo.length} zonas quedan terminadas`:'Zona terminada'}</span></label>`:''}</fieldset>
    ${sub?`<details ${hA(x)!=null?'open':''}><summary>Asignado (lo que se mandó)</summary>${asig}</details>`:''}${lab('Observaciones',`<textarea data-f="obs" rows="2">${esc(x.obs||'')}</textarea>`)}`;out();};
  const zh=()=>q2(sum(x.zs.map(z=>z.h||0)));
  const out=()=>{const t=k=>d.querySelector(`[data-o=${k}]`),h=hR(x);t('a').textContent=x.n>0&&x.h>0?`${nf(x.n)} operarios × ${nf(x.h)} h = ${ht(x.n*x.h)}`:'Sin asignar';t('r').textContent=h!=null?`${nf(x.rn)} operarios × ${nf(x.rh)} h = ${ht(h)}`:'Sin registrar (no se cuenta como 0)';
    const fa=hA(x)!=null&&h!=null?q2(hA(x)-h):0;t('p').innerHTML=x.ph>0?'No cuentan como trabajadas: explican el retraso en el resumen.':fa>0?`Se han hecho ${ht(fa)} menos de las asignadas. <button data-b="pf">Apuntar ${ht(fa)} perdidas</button>`:'Personal que falta, material que no llega, zona ocupada… Si no se ha trabajado nada, deja vacío lo real.';
    t('z').innerHTML=x.zs.length>1?(!x.zs.some(z=>z.h!=null)?'Sin repartir: las horas cuentan una sola vez, compartidas entre estas zonas.':h==null?'':zh()>h+.02?`<span class="venc">Las zonas suman ${ht(zh())} y el parte tiene ${ht(h)}.</span>`:h-zh()>.02?`Quedan ${ht(q2(h-zh()))} sin repartir.`:'Horas repartidas.'):'';};
  let err=null;const read=i=>{const f=i.dataset.f;if(!f)return;let v=i.value;if(f==='e'&&v==='+')return;const zz=/^zs\.(\d+)\.h$/.exec(f);if(zz||['n','h','rn','rh','q','ph'].includes(f)){v=parseNum(v);if(Number.isNaN(v)||v<0){err=zz?'Horas de la zona':i.closest('label').firstChild.textContent;return;}}if(zz){x.zs[+zz[1]].h=v;return;}x[f]=typeof v==='string'?v.trim():v;};
  d.addEventListener('change',async e=>{const f=e.target.dataset.f;if(!f)return;if(f==='e'&&e.target.value==='+'){const n=await newEmp();x.e=n?.id||x.e;body();return;}err=null;read(e.target);if(err)return nErr(err);if(f==='o')body();else out();});
  d.foot.innerHTML=`${nuevo?'':'<button class="dan" data-b="del">Eliminar</button>'}<span style="flex:1"></span><button data-a="x">Cancelar</button><button class="pri" data-b="save">Guardar</button>`;
  d.addEventListener('click',async e=>{const B=e.target.closest('[data-b]'),b=B?.dataset.b;if(!b)return;err=null;d.querySelectorAll('[data-f]').forEach(read);if(err)return nErr(err);
    if(b==='pf'){x.ph=q2(hA(x)-hR(x));body();d.querySelector('[data-f=pm]').focus();}
    if(b==='cop'){if(!(x.n>0&&x.h>0)){toast('No hay nada asignado');return;}x.rn=x.n;x.rh=x.h;body();}
    if(b==='zq'){x.zs.splice(+B.dataset.i,1);body();}
    if(b==='zp'){const v=await pickZ(x.zs,'Zonas en las que ha estado');if(v){const m=new Map(x.zs.map(z=>[zk(z),z]));x.zs=v.map(z=>m.get(zk(z))||{p:z.p,r:z.r,h:null});body();}}
    if(b==='eq'){const h=hR(x);if(!(h>0)){toast('Pon antes los operarios y las horas reales');return;}const k=x.zs.length,c=q2(h/k);x.zs.forEach((z,i)=>z.h=i?c:q2(h-c*(k-1)));body();}
    if(b==='del'&&confirm('¿Eliminar este parte?')){const o1=R.get(x.o),op=[{s:'pln',del:x.id}];
      // el inicio real lo ponía este parte: pasa al siguiente dato que haya
      if(o1&&o1.rini===x.f){const F=[...diasOf(o1).filter(q=>q.id!==x.id&&(hR(q)!=null||q.q!=null)).map(q=>q.f),...MK.filter(m=>m.ot===o1.id&&m.hl).map(m=>iso(new Date(m.created)))].sort()[0];if(F&&F!==x.f){const n=clone(o1);n.rini=F;op.push({s:'pln',v:n});}}
      await dbBatch(op);d.close();done?.();}
    if(b==='save'){if(!x.f||!x.e){alert('Faltan la fecha o la empresa.');return;}if(feMal(x.f)){alert(feTx(x.f));return;}if(!x.o&&!x.des){alert('Indica la orden o qué se ha hecho.');return;}if(x.ph>0&&!x.pm){alert('Elige el motivo de las horas perdidas.');return;}if(!(x.ph>0)){x.ph=null;x.pm='';}if(hA(x)==null&&hR(x)==null&&x.q==null&&!x.ph){alert('Pon los operarios y las horas, asignadas o reales.');return;}
      if((x.rn!=null)!==(x.rh!=null)){alert('En lo real faltan los operarios o las horas por operario.');return;}
      if(x.h>24||x.rh>24){alert('Un operario no puede hacer más de 24 horas en un día.');return;}const cp=inscr(x.e,obraOf(x.planId)||obHoy()),mx=Math.max(x.n||0,x.rn||0);if(cp>0&&mx>cp*2&&!confirm(`${eNm(x.e)} tiene ${nf(cp)} operario(s) inscritos en esta obra y has puesto ${nf(mx)}. ¿Seguir?`))return;if(hR(x)!=null&&x.f>today()&&!confirm('La fecha es futura y has puesto horas reales. ¿Seguir?'))return;
      if(x.zs.length<2)x.zs.forEach(z=>z.h=null);else if(zh()>(hR(x)??0)+.02){alert(`Las horas de las zonas suman ${fnum(zh())} h y el parte tiene ${hR(x)==null?'las horas reales sin poner':fnum(hR(x))+' h'}. Corrígelo antes de guardar.`);return;}
      const y=recs('dia').find(q=>q.id!==x.id&&mismo(q,x));if(y){alert(`Ya hay un parte de ${eNm(x.e)} para esa fecha y trabajo en ${zsNm(y)||'toda la orden'} (${ht(hA(y))} asignadas, ${ht(hR(y))} reales). Se abre ese para no duplicar horas.`);d.close();diaDlg(y,done,sub);return;}
      x.zs=x.zs.map(z=>({p:z.p,r:z.r,nm:zReg(z)?zNm(z):z.nm||'',h:z.h??null}));x.z=x.zs.length===1?{p:x.zs[0].p,r:x.zs[0].r,nm:x.zs[0].nm}:null;
      // más horas reales que las que da la plantilla de la empresa en el día: suele ser un parte repetido o con la fecha mal
      const ob=obraOf(x.planId)||obHoy(),cap=inscr(x.e,ob),H=calC().h||8,hd=hR(x);if(hd!=null&&cap){const otros=recs('dia').filter(q=>q.id!==x.id&&(obraOf(q.planId)||ob)===ob&&q.f===x.f&&q.e===x.e).map(hR).filter(v=>v!=null),tt=sum(otros)+hd;
        if(otros.length&&tt>cap*H*1.25+.01&&!confirm(`Con este parte ${eNm(x.e)} suma ${ht(q2(tt))} el ${fday(x.f)}, y con ${nf(cap)} operarios inscritos a ${nf(H)} h salen ${ht(cap*H)}. ¿Está bien la fecha? Aceptar: guardarlo así.`))return;}
      // no se aísla un tubo antes de que su zona tenga la prueba de presión conforme
      if(x.o&&/aisl/i.test(cat(R.get(x.o)?.cat).n)&&(x.q>0||hR(x)>0)){const am=await allMarks(),N=x.zs.map(z=>[z.p,zReg(z)?.name]),mal=am.filter(m=>m.mod==='cx'&&m.cat==='red'&&N.some(([p,n])=>n&&p===m.planId&&n===m.zona)&&(cxPhSt(m,'pru')!=='ok'||m.cx.pru?.d>x.f));
        if(mal.length&&!confirm(`${mal.map(m=>`${m.name||'Red de tubería'} (${m.zona}): ${cxPhSt(m,'pru')!=='ok'?'la prueba de presión no está conforme':'la prueba es del '+fday(m.cx.pru.d)}`).join('\n')}\n\nSe estaría aislando antes de la prueba. ¿Guardar el parte igualmente?`))return;}
      const ops=[],o0=R.get(x.o);x.planId=x.zs[0]?.p||o0?.planId||x.planId||S.plan?.id;ops.push({s:'pln',v:x});localStorage.setItem('plEmp',x.e);
      if(o0&&(hR(x)!=null||x.q!=null)){const o=clone(o0),c=$('#diZ')?.checked;
        if(c&&!fin0){const K=x.zs.map(zk),q0=R.get(x.id)?.q||0,F=o.z.filter(z=>K.includes(zk(z))&&z.est!=='hec').map(z=>[z,falta(o,z,!porPlano(o)&&x.zs.length===1?(x.q||0)-q0:0)]).filter(y=>y[1]);if(F.length&&!confirm(`${F.map(([z,y])=>faltaTx(o,z,y)).join('\n')}\n\n¿Dar la zona por terminada igualmente?`))return;}
        ordDia(o,x,c?true:fin0?false:null);if(JSON.stringify(o)!==JSON.stringify(o0)){hist(o,o0);ops.push({s:'pln',v:o});}}
      await dbBatch(ops);d.close();toast('Parte guardado');done?.();}});
  body();d.vig(()=>{d.querySelectorAll('[data-f]').forEach(read);return JSON.stringify(x);});d.showModal();}
// lista de partes: de una orden, o de un día
async function partes(f){await fresh();const o=R.get(f.o),d=win(`Partes de ${esc(o?.cod||fday(f.d))}`,'plw'),L=recs('dia').filter(x=>(!f.o||x.o===f.o)&&(!f.d||x.f===f.d&&enObra(x))).sort((a,b)=>a.f<b.f?1:-1);
  d.body.innerHTML=diaTab(L,true)+(o?`<div class="meta"><b>Horas:</b> previstas ${ht(hPrev(o))} · asignadas ${ht(real(o).a)} · reales ${ht(real(o).h)}</div>`:'');d.foot.innerHTML='<button data-b="new" class="pri">＋ Registrar parte</button><span style="flex:1"></span><button data-a="x">Cerrar</button>';
  const re=()=>{d.close();partes(f);nav();redrawAll();};d.addEventListener('click',e=>{const r=e.target.closest('[data-d]');if(r)diaDlg(R.get(r.dataset.d),re);if(e.target.closest('[data-b=new]')){const a=o?.asg?.[0];diaDlg(newDia({o:f.o||'',f:f.d||today(),e:a?.e||'',n:a?.n??null,h:a?.h??null}),re);}});d.showModal();}
const perT=x=>x.ph>0?`${ht(x.ph)} perdidas: ${(x.pm||'sin motivo').toLowerCase()}`:'',perd=x=>x.ph>0?`<br><small class="venc">${esc(perT(x))}</small>`:'';
const diaTab=(L,fe)=>L.length?`<div class="tw"><table class="plt"><tr>${fe?'<th>Fecha</th>':''}<th>Empresa</th><th>Trabajo</th><th>Zona</th><th class="n">Asignado</th><th class="n">Real</th><th class="n">Cantidad</th></tr>${L.map(x=>{const o=R.get(x.o);return `<tr data-d="${esc(x.id)}" class="tap">${fe?`<td>${fday(x.f)}</td>`:''}<td>${esc(eNm(x.e))}</td><td>${o?`<b>${esc(o.cod)}</b> ${esc(o.des||cat(o.cat).n)}`:x.o?'(orden borrada)':'– '+esc(x.des)}</td><td>${esc(zsNm(x)||(o?'Toda la orden':'—'))}</td><td class="n">${hA(x)!=null?`${nf(x.n)}×${nf(x.h)} = ${ht(hA(x))}`:'—'}</td><td class="n">${hR(x)!=null?`${nf(x.rn)}×${nf(x.rh)} = ${ht(hR(x))}`:'—'}${perd(x)}</td><td class="n">${qt(x.q,o?.ud)}</td></tr>`;}).join('')}</table></div>`:'<p class="meta">Sin partes.</p>';

/* ---------- Hojas de ruta ---------- */
// con empresa puesta, la parada solo lleva los trabajos de esa empresa
const suya=(o,e)=>!e||!o.asg?.length||o.asg.some(a=>a.e===e);
const parada=(z,e)=>({id:uid(),z:{p:z.p,r:z.r,nm:zNm(z)},ots:recs('ord').filter(o=>vivo(o)&&suya(o,e)&&o.z.some(q=>zk(q)===zk(z))).map(o=>o.id),ins:'',f:'',est:'pen'});
const newRut=()=>({id:uid(),k:'rut',planId:S.plan?.id,n:'',emp:'',ops:null,cua:'',ini:'',fin:'',obs:'',par:[],pts:[],page:S.page,created:Date.now()});
async function rutDlg(t0){await fresh();const t=clone(t0),nuevo=!R.has(t.id),d=win(nuevo?'Nueva hoja de ruta':'Hoja de ruta','plw');
  const body=()=>{const sc=d.body.scrollTop;d.body.innerHTML=`${lab('Nombre',inp('n',t.n,'placeholder="Ej.: Ruta de tuberías semana 2"'))}<div class="three">${lab('Empresa',sel('emp',empL(t.emp),t.emp))}${lab('Cuadrilla',inp('cua',t.cua))}${lab('Operarios',num('ops',t.ops))}</div>
    <div class="two">${lab('Desde',dat('ini',t.ini))}${lab('Hasta',dat('fin',t.fin))}</div>
    <h4>Paradas en orden (${t.par.length}) <small class="meta">arrastra ☰ o usa las flechas · no cambia las fechas de las órdenes</small></h4>
    <div id="rtL">${t.par.map((x,i)=>`<div class="rtp" data-i="${i}"><span class="rth">☰</span><b>${i+1}</b><div><div>${x.z?esc(zNm(x.z)):'(sin zona)'}</div><small>${x.ots?.map(q=>esc(R.get(q)?R.get(q).cod+' '+(R.get(q).des||cat(R.get(q).cat).n):'(borrada)')).join(' · ')||'Sin actividades'}${x.est==='pen'&&parEst(x)!=='pen'?` · <b style="color:${ZE[parEst(x)][1]}">${ZE[parEst(x)][0]} según sus trabajos</b>`:''} <button data-b="ots" data-i="${i}">✎</button></small>
      <div class="two">${inp(`par.${i}.ins`,x.ins,'placeholder="Instrucciones"')}<span class="inrow">${dat(`par.${i}.f`,x.f)}${sel(`par.${i}.est`,Object.entries(ZE).map(([k,v])=>[k,v[0]]),x.est)}</span></div></div><span class="rtb"><button data-b="pdup" data-i="${i}" title="Repetir esta zona más adelante">⧉</button><button data-b="up" data-i="${i}" ${i?'':'disabled'}>▲</button><button data-b="dn" data-i="${i}" ${i<t.par.length-1?'':'disabled'}>▼</button><button data-b="pdel" data-i="${i}">✕</button></span></div>`).join('')||'<p class="meta">Añade zonas en el orden en que se van a ejecutar.</p>'}</div>
    <div><button data-b="padd">＋ Zonas</button>${t.emp?` <button data-b="ptra">Traer los trabajos de ${esc(eNm(t.emp))}</button>`:''}</div>${t.pts?.length?`<div class="meta">Recorrido dibujado en el plano (${t.pts.length} puntos). Al reordenar cambian los números, no el dibujo. <button data-b="pdib">Unir las paradas en orden</button></div>`:''}${lab('Observaciones',`<textarea data-f="obs" rows="2">${esc(t.obs||'')}</textarea>`)}`;
    d.foot.innerHTML=`${nuevo?'':'<button class="dan" data-b="del">Eliminar</button><button data-b="sem">⧉ Semana siguiente</button><button data-b="rec">Repetir…</button><button data-b="pdf">Hoja (PDF)</button>'}<span style="flex:1"></span><button data-a="x">Cancelar</button><button class="pri" data-b="save">Guardar</button>`;d.body.scrollTop=sc;};
  let err=null;const read=()=>{err=null;d.querySelectorAll('[data-f]').forEach(i=>{const K=i.dataset.f.split('.');let v=i.value.trim();if(K[0]==='ops'){v=parseNum(v);if(Number.isNaN(v)||v<0){err='Operarios';return;}}let q=t;for(const k of K.slice(0,-1))q=q[k];q[K[K.length-1]]=v;});};
  const mv=(a,b)=>{const [x]=t.par.splice(a,1);t.par.splice(b,0,x);};
  const save=async()=>{read();if(err){nErr(err);return false;}if(!t.n){alert('Pon un nombre a la ruta.');return false;}if(!t.par.length&&t.pts.length<2){alert('La ruta no tiene paradas ni recorrido.');return false;}if(t.ini&&t.fin&&t.fin<t.ini){alert('La fecha «Hasta» es anterior a «Desde».');return false;}if(t.fin&&!t.ini)t.ini=t.fin;t.planId=t.pts.length?t.planId:t.par[0]?.z?.p||t.planId;await put(t);return true;};
  const copia=k=>{const n=clone(t),f=s=>s?addD(s,7*k):'';n.id=uid();n.ini=f(n.ini);n.fin=f(n.fin);n.created=Date.now()+k;n.par.forEach(x=>{x.id=uid();x.f=f(x.f);x.est='pen';});n.n=t.n.replace(/ \(sem\. \d\d\/\d\d\)$/,'')+` (sem. ${fc(lunes(n.ini))})`;return n;};
  d.addEventListener('click',async e=>{const b=e.target.closest('[data-b]');if(!b)return;const k=b.dataset.b,i=+b.dataset.i;read();
    if(k==='up'||k==='dn'){mv(i,k==='up'?i-1:i+1);body();}if(k==='pdel'){t.par.splice(i,1);body();}if(k==='pdib'&&confirm('¿Quitar el recorrido dibujado y unir las paradas en línea recta, en su orden?')){t.pts=[];body();}
    if(k==='padd'){const v=await pickZ(t.par.map(x=>x.z).filter(Boolean),'Zonas de la ruta');if(v){const s=new Set(v.map(zk)),h=new Set(t.par.map(x=>zk(x.z)));t.par=[...t.par.filter(x=>!x.z||s.has(zk(x.z))),...v.filter(z=>!h.has(zk(z))).map(z=>parada(z,t.emp))];body();}}
    if(k==='pdup'){t.par.splice(i+1,0,{...clone(t.par[i]),id:uid(),est:'pen'});body();}
    // una parada por trabajo y zona, en el orden de las fechas; la fecha de cada zona sale de su parte de la cantidad
    if(k==='ptra'){const L=recs('ord').filter(o=>vivo(o)&&mismaOb(o,t.planId)&&dates(o)&&o.asg?.some(a=>a.e===t.emp)&&(!t.ini||o.fin>=t.ini)&&(!t.fin||o.ini<=t.fin)).sort((a,b)=>a.ini.localeCompare(b.ini)||cmpN(a.cod,b.cod)),P=[];
      for(const o of L){const n=wdays(o.ini,o.fin)||1,T=qPrev(o),all=T>0&&o.z.every(z=>z.q!=null);let c=0;o.z.forEach((z,j)=>{const f=finOf(o.ini,Math.min(n,Math.floor((all?c/T:j/o.z.length)*n+1e-6)+1));c+=z.q||0;if(z.est!=='hec'&&(!t.ini||f>=t.ini||j===o.z.length-1||o.ini<t.ini)&&(!t.fin||f<=t.fin))P.push({...parada(z,t.emp),ots:[o.id],f:t.ini&&f<t.ini?t.ini:f});});}
      if(!P.length){alert(`${eNm(t.emp)} no tiene trabajos pendientes con fechas${t.ini||t.fin?' entre las de la ruta':''}.`);return;}
      if(t.par.length&&!confirm(`Se cambian las ${t.par.length} paradas actuales por ${P.length} sacadas de los trabajos de ${eNm(t.emp)}. ¿Seguir?`))return;
      t.par=P;if(t.ops==null)t.ops=inscr(t.emp);t.ini=t.ini||P[0].f;body();toast(`${P.length} paradas, en el orden de las fechas`);}
    if(k==='ots'){const x=t.par[i],L=recs('ord').filter(o=>x.ots?.includes(o.id)||o.est!=='can'&&mismaOb(o,t.planId)).map(o=>[o,o.z.some(z=>zk(z)===zk(x.z))]),it=([o])=>[o.id,o.cod+' '+(o.des||cat(o.cat).n),`${fc(o.ini)} → ${fc(o.fin)}`],v=await pick('Actividades de la parada',[['En esta zona',L.filter(q=>q[1]).map(it)],['Otras órdenes',L.filter(q=>!q[1]).map(it)]].filter(g=>g[1].length),x.ots||[]);if(v){x.ots=v;body();}}
    if(k==='save'&&await save()){d.close();redrawAll();toast('Ruta guardada');}
    if(k==='del'&&confirm(`¿Eliminar la ruta «${t.n}»?`)){await dbBatch([{s:'pln',del:t.id}]);d.close();redrawAll();}
    if(k==='sem'||k==='rec'){if(!t.ini){alert('Pon antes la fecha «Desde».');return;}let n=1;if(k==='rec'){n=parseNum(await ask('Repetir cada semana','¿Cuántas semanas más?','4','',true));if(n==null)return;if(!Number.isInteger(n)||n<1||n>52){alert('Pon un número de semanas entre 1 y 52.');return;}}if(!await save())return;await put(...Array.from({length:n},(_,j)=>copia(j+1)));d.close();redrawAll();toast(n>1?`${n} rutas creadas, una por semana`:'Ruta copiada a la semana siguiente');}
    if(k==='pdf'&&await save()){d.close();repRut(R.get(t.id));}});
  // al elegir la empresa, las paradas se quedan solo con sus trabajos
  d.addEventListener('change',e=>{if(e.target.dataset.f!=='emp')return;read();let q=0;for(const x of t.par){const n=(x.ots||[]).filter(k=>!R.get(k)||suya(R.get(k),t.emp));q+=(x.ots||[]).length-n.length;x.ots=n;}body();if(q)toast(`Quitados ${q} trabajo(s) de otras empresas`);});
  // arrastrar por ☰ (dedo, lápiz o ratón)
  d.body.addEventListener('pointerdown',e=>{const h=e.target.closest('.rth');if(!h)return;e.preventDefault();read();const row=h.closest('.rtp'),L=row.parentNode;row.classList.add('mv');
    const m=v=>{const o=[...L.querySelectorAll('.rtp:not(.mv)')].find(q=>{const r=q.getBoundingClientRect();return v.clientY<r.top+r.height/2;});L.insertBefore(row,o||null);v.preventDefault();},u=()=>{document.removeEventListener('pointermove',m);document.removeEventListener('pointerup',u);document.removeEventListener('pointercancel',u);t.par=[...L.querySelectorAll('.rtp')].map(q=>t.par[+q.dataset.i]);body();};
    document.addEventListener('pointermove',m,{passive:false});document.addEventListener('pointerup',u);document.addEventListener('pointercancel',u);});
  body();d.vig(()=>{read();return JSON.stringify(t);});d.showModal();}

/* ---------- Vistas ---------- */
const VW={v:'plano',over:false,cal:localStorage.getItem('plCal')||'gantt',d:today(),span:+localStorage.getItem('plSpan')||35,grp:'',rec:'dia',wOpen:false};
const PF={sc:'obra',pl:'',cat:'',emp:'',enc:'',est:'',q:''};
const scP=()=>PF.sc==='plan'&&S.plan?[S.plan]:PF.sc==='obra'?obraPlans():S.plans;
const inSc=(o,ids)=>o.z?.length?o.z.some(z=>ids.has(z.p)):ids.has(o.planId)||PF.sc==='all';
function ords(){const ids=new Set(scP().map(p=>p.id)),q=fold(PF.q);return recs('ord').filter(o=>inSc(o,ids)||!planOf(o.planId)&&PF.sc!=='plan').filter(o=>(!PF.pl||o.z.some(z=>zPl(z)===PF.pl))&&(!PF.cat||o.cat===PF.cat)&&(!PF.emp||(o.asg||[]).some(a=>a.e===PF.emp))&&(!PF.enc||o.enc===PF.enc)&&(!PF.est||o.est===PF.est)&&(!q||fold([o.cod,o.des,cat(o.cat).n,o.obs,...o.z.map(zNm)].join(' ')).includes(q)))
  .sort((a,b)=>(a.ini||'9999').localeCompare(b.ini||'9999')||cmpN(a.cod,b.cod));}
const filt=()=>{const s=(k,L)=>`<select data-pf="${k}">${L.map(([v,t])=>`<option value="${esc(v)}" ${PF[k]===v?'selected':''}>${esc(t)}</option>`).join('')}</select>`;return `<div class="plf">${s('sc',[['obra','Esta obra'],['plan','Plano actual'],['all','Todas las obras']])}${s('pl',[['','Planta'],...plantas().map(p=>[p,p])])}${s('cat',[['','Categoría'],...cfg().cats.map(c=>[c.id,c.n])])}${s('emp',empL(PF.emp,'Empresa',PF.sc==='all'))}${s('enc',[['','Encargado'],...encs().map(p=>[p,p])])}${s('est',[['','Estado'],...Object.entries(EST).map(([k,v])=>[k,v[0]])])}<input data-pf="q" placeholder="Buscar" value="${esc(PF.q)}"></div>`;};
const VIEWS={
  ord(){const L=ords();return `<div class="plh"><h2>Trabajos</h2><button class="pri" data-v="nord">＋ Orden</button></div>${filt()}${L.length?`<div class="tw"><table class="plt big"><tr><th>Orden</th><th>Zonas</th><th>Previsto</th><th>Empresa</th><th class="n">Cantidad</th><th class="n">Horas</th><th>Estado</th></tr>${L.map(o=>{const t=real(o),q=qPrev(o),p=pct(t.q,q),h=hPrev(o);return `<tr class="tap" data-ord="${esc(o.id)}"><td><i class="dt" style="background:${esc(cat(o.cat).c)}"></i><b>${esc(o.cod)}</b>${o.prio==1?' <span class="venc">▲</span>':''}<br><small>${esc(o.des||cat(o.cat).n)}</small></td><td>${o.z.length===1?esc(zNm(o.z[0])):o.z.length?`${o.z.length} zonas<br><small>${o.z.filter(z=>z.est==='hec').length} terminada(s)</small>`:'<span class="venc">sin zonas</span>'}</td><td>${dates(o)?`${fday(o.ini)}<br>${fday(o.fin)}`:'<span class="venc">sin fechas</span>'}</td><td>${esc((o.asg||[]).map(a=>`${eNm(a.e)}${a.n?` (${nf(a.n)})`:''}`).join(', ')||'Sin asignar')}</td><td class="n">${qt(t.q,o.ud)}<br><small>de ${qt(q,o.ud)}${p!=null?` · ${p} %`:''}</small>${vivo(o)&&mCam.get(o.id)?.length?'<br><small class="venc">ha cambiado la medición</small>':''}</td><td class="n">${ht(t.h)}<br><small>de ${ht(h)}</small></td><td>${estB(o.est)}${o.est==='blo'?`<br><small>${esc(o.bq?.mot||'')}</small>`:''}</td></tr>`;}).join('')}</table></div>`:'<p class="plE">No hay órdenes con este filtro. Crea una aquí o selecciona zonas en el plano.</p>'}`;},
  mat(){const L=ords().filter(o=>o.est!=='can'),M=L.flatMap(o=>(o.mat||[]).map(m=>[o,m])),n=M.filter(x=>!matOk(x[1])).length;return `<div class="plh"><h2>Materiales</h2><button class="pri" data-v="nmat">＋ Material</button></div>${filt()}${M.length?`<p><b>${n}</b> de ${M.length} sin tener en obra. Toca una línea para apuntar la entrega.</p>${matTab(M)}`:'<p class="plE">Ninguna orden tiene materiales. Apunta los que tardan en llegar o los que hay que revisar al recibirlos.</p>'}`;},
  cal(){const L=ords(),W=avisos(L);return `<div class="plh"><h2>Calendario</h2><button data-v="repr">↻ Reprogramar</button><span class="seg3">${[['gantt','Gantt'],['mes','Mes'],['sem','Semana'],['dia','Día']].map(([k,t])=>`<button data-cal="${k}" class="${VW.cal===k?'on':''}">${t}</button>`).join('')}</span><button data-nav="-1">‹</button><input type="date" data-day value="${VW.d}"><button data-nav="1">›</button><button data-nav="0">Hoy</button>${VW.cal==='gantt'?`<select data-span>${[[7,'1 semana'],[35,'5 semanas'],[91,'3 meses'],[182,'6 meses']].map(([k,t])=>`<option value="${k}" ${VW.span===k?'selected':''}>${t}</option>`).join('')}</select><select data-grp>${[['','Sin agrupar'],['pl','Por planta'],['cat','Por categoría'],['emp','Por empresa'],['enc','Por encargado'],['est','Por estado']].map(([k,t])=>`<option value="${k}" ${VW.grp===k?'selected':''}>${t}</option>`).join('')}</select>`:''}</div>${filt()}
    ${W.length?`<details class="plw1" ${VW.wOpen?'open':''}><summary>${avTit(W)}</summary>${W.slice(0,60).map(w=>`<div class="tap" ${w.e?`data-emp="${esc(w.e)}"`:`data-ord="${esc(w.o)}"`}>${w.m}</div>`).join('')}${W.length>60?`<div>… y ${W.length-60} más</div>`:''}</details>`:''}${CAL[VW.cal](L)}`;},
  rut(){const ids=new Set(scP().map(p=>p.id)),L=recs('rut').filter(t=>ids.has(t.planId)||t.par.some(x=>ids.has(x.z?.p))).sort((a,b)=>(b.ini||'').localeCompare(a.ini||''));return `<div class="plh"><h2>Hojas de ruta</h2><button class="pri" data-v="nrut">＋ Por orden de zonas</button><button data-v="drut">Dibujar en el plano</button></div>${L.length?L.map(t=>`<button class="plo" data-rut="${esc(t.id)}"><i style="background:${esc(emp(t.emp)?.c||'#7c3aed')}"></i><span><b>${esc(t.n)}</b>${t.pts?.length?' · dibujada':''}<small>${t.ini?fday(t.ini)+(t.fin&&t.fin!==t.ini?' a '+fday(t.fin):''):'Sin fecha'} · ${esc(eNm(t.emp))}${t.cua?' · '+esc(t.cua):''}${t.ops?` · ${nf(t.ops)} operarios`:''}</small><small>${t.par.map((x,i)=>`${i+1}. ${esc(zNm(x.z))}${x.est==='hec'?' ✓':''}`).join('  →  ')||'Solo recorrido'}</small></span><b>${t.par.filter(x=>x.est==='hec').length}/${t.par.length}</b></button>`).join(''):'<p class="plE">Todavía no hay rutas.</p>'}`;},
  rec(){const dia=VW.rec==='dia';return `<div class="plh"><h2>${{dia:'Personal del día',emp:'Empresas',uni:'Unidades',cfg:'Ajustes'}[VW.rec]}</h2>${dia?`<button data-nav="-1">‹</button><input type="date" data-day value="${VW.d}"><button data-nav="1">›</button><button data-nav="0">Hoy</button>`:''}</div>${REC[VW.rec]()}`;},
  res(){return `<div class="plh"><h2>Resumen de producción</h2><button class="pri" data-v="pdf">Informe (PDF)</button><button data-v="csv">Órdenes (CSV)</button><button data-v="csvh">Horas (CSV)</button></div>${filt()}${resum(ords())}`;}};
/* Gantt y calendarios */
const grpK={pl:o=>uniqL(o.z.map(zPl)),cat:o=>[cat(o.cat).n],emp:o=>uniqL((o.asg||[]).map(a=>eNm(a.e))),enc:o=>[o.enc||''],est:o=>[EST[o.est][0]]};
const CAL={
  gantt(L){const N=VW.span,t0=lunes(VW.d),t1=addD(t0,N-1),pw=N<=7?110:N<=35?34:N<=91?14:8,X=s=>diff(t0,s)*pw,V=L.filter(o=>dates(o)&&o.ini<=t1&&o.fin>=t0||o.rini&&o.rini<=t1&&(o.rfin||today())>=t0),sin=L.filter(o=>!dates(o));
    let G=[['',V]];if(VW.grp){const m=new Map();V.forEach(o=>{const k=grpK[VW.grp](o);(k.length?k:['Sin asignar']).forEach(q=>{q=q||'Sin asignar';m.has(q)?m.get(q).push(o):m.set(q,[o]);});});G=[...m].sort((a,b)=>cmpN(a[0],b[0]));}
    const days=Array.from({length:N},(_,i)=>addD(t0,i)),rows=[];G.forEach(([g,A])=>{if(g)rows.push({g});A.forEach(o=>rows.push({o}));});const H=38,yy=new Map();rows.forEach((r,i)=>{if(r.o&&!yy.has(r.o.id))yy.set(r.o.id,i*H);});
    const head=days.map((s,i)=>{const show=pw>=30||D(s).getDay()===1;return `<div class="gd${isWD(s)?'':' nl'}${s===today()?' hoy':''}" style="left:${i*pw}px;width:${pw}px">${show?(pw>=100?dw(s)+' ':'')+fc(s):''}</div>`;}).join('');
    const bg=days.map((s,i)=>isWD(s)&&s!==today()?'':`<div class="gb${s===today()?' hoy':''}" style="left:${i*pw}px;width:${pw}px;height:${rows.length*H}px"></div>`).join('');
    const bars=rows.map((r,i)=>{if(r.g)return `<div class="gg" style="top:${i*H}px;width:${N*pw}px">${esc(r.g)}</div>`;const o=r.o;let h='';if(dates(o)){const x=X(o.ini),w=X(o.fin)+pw-x,p=pct(real(o).q,qPrev(o));h+=`<div class="gbar${vivo(o)?'':' fix'}" data-g="${esc(o.id)}" style="top:${i*H+5}px;left:${x}px;width:${w}px;background:${esc(cat(o.cat).c)};${o.est==='can'?'opacity:.35;':''}outline:${o.est==='blo'?'3px solid #dc2626':'none'}"><span>${esc(o.cod)} ${esc(o.des||cat(o.cat).n)}${p!=null?` · ${p} %`:''}</span>${vivo(o)?'<i class="gr"></i>':''}</div>`;}
      if(o.rini){const f=o.rfin||(vivo(o)?today():o.rini),x=X(o.rini);h+=`<div class="grl" style="top:${i*H+29}px;left:${x}px;width:${Math.max(pw,X(f)+pw-x)}px"></div>`;}return h;}).join('');
    const arr=[...yy.keys()].flatMap(id=>(R.get(id).dep||[]).filter(k=>yy.has(k)&&dates(R.get(k))&&dates(R.get(id))).map(k=>{const a=R.get(k),b=R.get(id),x1=X(a.fin)+pw,y1=yy.get(k)+16,x2=X(b.ini),y2=yy.get(id)+16,c=b.ini<=a.fin?'#dc2626':'#475569';return `<path d="M${x1} ${y1}h6V${(y1+y2)/2}H${x2-8}V${y2}h7" stroke="${c}" fill="none" stroke-width="1.6"/><path d="M${x2} ${y2}l-6 -4v8z" fill="${c}"/>`;})).join('');
    return `<div class="gantt"><div class="gl"><div class="gh"></div>${rows.map(r=>r.g?`<div class="gn g">${esc(r.g)}</div>`:`<div class="gn tap" data-ord="${esc(r.o.id)}"><b>${esc(r.o.cod)}</b> ${esc(r.o.des||cat(r.o.cat).n)}</div>`).join('')}</div><div class="gs"><div class="gh" style="width:${N*pw}px">${head}</div><div class="ga" data-pw="${pw}" style="width:${N*pw}px;height:${rows.length*H}px">${bg}${bars}<svg width="${N*pw}" height="${rows.length*H}">${arr}</svg></div></div></div>
      <p class="meta">Barra gruesa: previsto (arrástrala para mover fechas; por el borde derecho, para cambiar la duración). Línea verde fina: real. Gris: no laborable.${V.length?'':' <b>No hay órdenes en estas fechas.</b>'}</p>${sin.length?`<p><b>Sin fechas:</b> ${sin.map(o=>`<button data-ord="${esc(o.id)}">${esc(o.cod)}</button>`).join(' ')}</p>`:''}`;},
  mes(L){const a=VW.d.slice(0,8)+'01',t0=lunes(a),b=addD(a.slice(0,8)+'28',4).slice(0,8)+'01',n=Math.ceil(diff(t0,b)/7)*7;return `<h3>${esc(D(a).toLocaleDateString('es-ES',{month:'long',year:'numeric'}))}</h3><div class="mes">${['lun','mar','mié','jue','vie','sáb','dom'].map(x=>`<b>${x}</b>`).join('')}${Array.from({length:n},(_,i)=>{const s=addD(t0,i),A=L.filter(o=>o.est!=='can'&&dates(o)&&o.ini<=s&&s<=o.fin&&isWD(s));return `<div class="${s.slice(0,7)===a.slice(0,7)?'':'out'}${isWD(s)?'':' nl'}${s===today()?' hoy':''}" data-dd="${s}"><small>${+s.slice(8)}</small>${A.slice(0,5).map(o=>`<span data-ord="${esc(o.id)}" style="background:${esc(cat(o.cat).c)}">${esc(o.cod)} ${esc(o.des||cat(o.cat).n)}</span>`).join('')}${A.length>5?`<em>+${A.length-5} más</em>`:''}</div>`;}).join('')}</div>`;},
  sem(L){const t0=lunes(VW.d);return `<div class="semv">${Array.from({length:7},(_,i)=>{const s=addD(t0,i);return `<div class="${isWD(s)?'':'nl'}${s===today()?' hoy':''}"><h4 data-dd="${s}">${dw(s)} ${fc(s)}</h4>${isWD(s)?L.filter(o=>o.est!=='can'&&dates(o)&&o.ini<=s&&s<=o.fin).map(oCard).join(''):'<small>No laborable</small>'}</div>`;}).join('')}</div>`;},
  dia(L){const s=VW.d,A=L.filter(o=>o.est!=='can'&&dates(o)&&o.ini<=s&&s<=o.fin),Q=recs('rut').filter(t=>t.ini&&rutDia(t,s));return `<h3>${esc(D(s).toLocaleDateString('es-ES',{weekday:'long',day:'numeric',month:'long'}))}${isWD(s)?'':' · no laborable'} <button data-v="verdia">Ver en el plano</button></h3>${A.map(oCard).join('')||'<p class="meta">Nada planificado.</p>'}${Q.length?`<h4>Rutas</h4>${Q.map(t=>`<button class="plo" data-rut="${esc(t.id)}"><span><b>${esc(t.n)}</b><small>${t.par.map((x,i)=>`${i+1}. ${esc(zNm(x.z))}`).join(' → ')}</small></span></button>`).join('')}`:''}<h4>Partes del día</h4>${diaTab(recs('dia').filter(x=>x.f===s&&(PF.sc==='all'||(PF.sc==='plan'?aquiD(x):enObra(x)))))}`;}};
const oCard=o=>`<button class="plo" data-ord="${esc(o.id)}"><i style="background:${esc(cat(o.cat).c)}"></i><span><b>${esc(o.cod)}</b> ${esc(o.des||cat(o.cat).n)}<small>${o.z.length>3?`${o.z.length} zonas: `:''}${esc(o.z.slice(0,3).map(zNm).join(', ')||'Sin zonas')}${o.z.length>3?'…':''}</small><small>${esc((o.asg||[]).map(a=>`${eNm(a.e)} · ${nf(a.n)||'?'} op.`).join(' + ')||'Sin empresa')}</small></span>${estB(o.est)}</button>`;
/* Recursos */
const REC={
  dia(){const s=VW.d,L0=recs('dia').filter(x=>x.f===s),L=L0.filter(enObra).sort((a,b)=>cmpN(eNm(a.e),eNm(b.e))),H=calC().h||8,g={};L.forEach(x=>{const e=g[x.e]??={a:0,r:0,na:0,nr:0};if(hA(x)!=null){e.a+=hA(x);e.na++;}if(hR(x)!=null){e.r+=hR(x);e.nr++;}});
    return `<div class="plh"><b>${esc(D(s).toLocaleDateString('es-ES',{weekday:'long',day:'numeric',month:'long'}))}${isWD(s)?'':' · no laborable'}</b><button data-v="traer">Traer lo previsto para este día</button><button class="pri" data-v="ndia">＋ Asignar cuadrilla</button></div>${diaTab(L)}${L0.length>L.length?`<p class="meta">En otras obras hay ${L0.length-L.length} parte(s) más ese día, no sumados aquí.</p>`:''}
    ${Object.keys(g).length?`<h4>Total por empresa</h4><table class="plt"><tr><th>Empresa</th><th class="n">Asignadas</th><th class="n">Reales</th><th>Personal</th></tr>${Object.entries(g).map(([k,v])=>{const c=inscr(k),m=Math.max(v.a,v.r);return `<tr><td>${esc(eNm(k))}</td><td class="n">${ht(v.na?v.a:null)}</td><td class="n">${ht(v.nr?v.r:null)}</td><td>${c?(m>c*H+.01?`<span class="venc">Pasa de ${nf(c)} inscritos × ${nf(H)} h = ${ht(c*H)}</span>`:`dentro de sus ${nf(c)} inscritos`):'inscritos sin indicar'}</td></tr>`;}).join('')}</table>`:''}`;},
  emp(){const L=empsOb();return `<p class="meta">Las de esta obra. Para traer una que ya tengas en otra: Inicio › la obra › Empresas.</p><div><button class="pri" data-v="nemp">＋ Empresa</button></div>${L.map(e=>{const O=recs('ord').filter(o=>vivo(o)&&(o.asg||[]).some(a=>a.e===e.id));return `<button class="plo" data-emp="${esc(e.id)}"><i style="background:${esc(e.c)}"></i><span><b>${esc(e.n)}</b><small>${esc(e.esp||'Sin especialidad')} · ${(c=>c?nf(c)+' inscritos':'inscritos sin indicar')(inscr(e.id))} · ${O.length?'en '+esc(O.map(o=>o.cod).join(', ')):'sin órdenes activas'}</small></span></button>`;}).join('')||'<p class="plE">Esta obra aún no tiene empresas.</p>'}`;},
  uni(){const L=recs('uni');return `<p class="meta">Una unidad de planificación es un grupo de zonas que se ejecuta como una sola actuación. Se crea en el plano: Seleccionar → Agrupar.</p>${L.map(u=>`<button class="plo" data-uni="${esc(u.id)}"><span><b>${esc(u.n)}</b><small>${esc(u.z.map(zNm).join(', '))}</small></span></button>`).join('')||'<p class="plE">Aún no hay unidades.</p>'}`;},
  cfg(){const c={...cfg(),cal:calC()},O=fById(obHoy())?.name;return `<div class="plc"><fieldset><legend>Calendario laboral ${O?'de '+esc(O):'de los planos sin obra'}</legend><div class="wd">${[[1,'L'],[2,'M'],[3,'X'],[4,'J'],[5,'V'],[6,'S'],[0,'D']].map(([k,t])=>`<button data-wd="${k}" class="${c.cal.dias.includes(k)?'on':''}">${t}</button>`).join('')}</div>${lab('Jornada (horas)',`<input data-cf="h" inputmode="decimal" value="${nf(c.cal.h)}">`)}
    <div><b>Festivos y cierres</b> <input type="date" id="plFe"> <button data-v="afe">＋ Añadir</button></div><div>${c.cal.fest.slice().sort().map(f=>`<button data-fe="${f}">${fday(f)} ✕</button>`).join(' ')||'<span class="meta">Ninguno: los festivos cuentan como laborables hasta que los añadas.</span>'}</div><p class="meta">Al cambiar el calendario, las órdenes conservan sus fechas; se recalculan cuando las edites.</p></fieldset>
    <fieldset><legend>Categorías</legend>${c.cats.map((x,i)=>`<div class="inrow"><input type="color" data-ct="${i}.c" value="${esc(x.c)}"><input data-ct="${i}.cod" value="${esc(x.cod)}" style="max-width:76px"><input data-ct="${i}.n" value="${esc(x.n)}"><button data-cd="${i}">✕</button></div>`).join('')}<div><button data-v="act">＋ Categoría</button></div></fieldset>
    <fieldset><legend>Colores de los estados</legend>${Object.entries(EST).map(([k,v])=>`<div class="inrow"><input type="color" data-ce="${k}" value="${esc(eC(k))}"><span style="align-self:center">${v[0]}</span></div>`).join('')}</fieldset></div>`;}};
const saveCfg=async c=>{await put(c);view();drawMarks();};
function empDlg(e0,ob=obHoy()){const e=clone(e0),fo=fById(ob),d=win('Empresa');d.body.innerHTML=`${lab('Nombre',inp('n',e.n))}<div class="two">${lab('Especialidad',inp('esp',e.esp))}${lab(fo?'Operarios inscritos en esta obra':'Operarios inscritos',num('cap',inscr(e.id,ob)))}</div><p class="meta">Los que tiene dados de alta${fo?` en ${esc(fo.name)}`:''}. No hace falta tocarlo si un día vienen menos: eso se apunta en el parte.</p>${lab('Color',`<input type="color" data-f="c" value="${esc(e.c)}">`)}${lab('Observaciones',`<textarea data-f="obs" rows="2">${esc(e.obs||'')}</textarea>`)}`;
  d.foot.innerHTML='<button class="dan" data-b="del">Eliminar</button><span style="flex:1"></span><button data-a="x">Cancelar</button><button class="pri" data-b="save">Guardar</button>';
  d.addEventListener('click',async ev=>{const b=ev.target.closest('[data-b]')?.dataset.b;if(!b)return;if(b==='del'){const n=recs('ord').filter(o=>(o.asg||[]).some(a=>a.e===e.id)).length+recs('dia').filter(x=>x.e===e.id).length+recs('rut').filter(x=>x.emp===e.id).length;if(n){alert(`No se puede eliminar: aparece en ${n} orden(es), parte(s) o ruta(s).`);return;}if(!confirm(`¿Eliminar «${e.n}»?`))return;await dbBatch([{s:'pln',del:e.id}]);d.close();view();return;}
    let cap=null;d.querySelectorAll('[data-f]').forEach(i=>{if(i.dataset.f==='cap')cap=parseNum(i.value);else e[i.dataset.f]=i.value.trim();});if(!e.n){alert('Pon el nombre.');return;}if(Number.isNaN(cap)||cap<0)return nErr('Operarios inscritos');if(recs('emp').some(x=>x.id!==e.id&&fold(x.n)===fold(e.n))){alert('Ya hay una empresa con ese nombre.');return;}if(fo){if((cap||null)!==inscr(e.id,ob))await inscrPon(ob,{[e.id]:cap||0});}else e.cap=cap;await put(e);d.close();view();drawMarks();});d.vig(()=>[...d.querySelectorAll('[data-f]')].map(i=>i.value.trim()).join('\n'));d.showModal();}
/* Cargar empresas o partidas desde un archivo de Excel: se enseña qué columna es cada cosa y lo que se va a añadir, y nada se guarda hasta aceptar */
const XT={part:{t:'Cargar partidas del contrato',que:'partida(s)',pl:[['Código','Partida','Unidad','Cantidad'],['04.02.01','Conducto de chapa galvanizada 0,8 mm','m²',1250.5],['04.02.02','Fancoil FC-01','ud','']],an:[18,70,10,14],f:'Plantilla partidas.xlsx'},
  con:{t:'Cargar partidas contradictorias',que:'partida(s)',pl:[['Código','Partida','Unidad'],['PC-01','Compuerta cortafuegos no prevista en proyecto','ud']],an:[18,70,10],f:'Plantilla contradictorias.xlsx'},
  emp:{t:'Cargar empresas',que:'empresa(s)',pl:[['Empresa','Especialidad','Operarios'],['Empresa de ejemplo','Conductos',4]],an:[34,26,12],f:'Plantilla empresas.xlsx'}};
function xlFilas(k,R,C,hd,NU){if(k==='con')k='part';const L=[],fu={sin:0,cab:0};const g=(l,f)=>C[f]!=null?String(l[C[f]]||'').trim():'';
  const cq=(l,i)=>{const s=g(l,'cq');if(!s)return '';const n=NU?.has(i+','+C.cq)?+s:parseNum(s.replace(/\s*[a-zñ²³.]+$/i,''));return n>0?n:'';};
  for(const [i,l] of R.entries()){if(i<=hd||!l.some(Boolean))continue;
    if(k==='part'){const cod=g(l,'cod').replace(/\s+/g,' '),des=g(l,'des').replace(/\s+/g,' '),ud=g(l,'ud');if(!/[a-zñ]/i.test(des)||C.cod!=null&&!cod||C.cod==null&&C.ud!=null&&!ud){fu.sin++;continue;}L.push(C.cq!=null?[cod,des,ud,cq(l,i)]:[cod,des,ud]);}
    else{const n=g(l,'n').slice(0,80);if(!/[a-zñ0-9]/i.test(n)){fu.sin++;continue;}L.push([n,g(l,'esp').slice(0,60),g(l,'cap')]);}}
  return {L,fu};}
function xlDlg(k,file,hojas,fin){const T=XT[k],D=XK[k],d=win(T.t,'ob');if(k==='con')k='part';let h=-1,X=null;
  // la hoja que mejor encaja: más filas válidas
  const pon=i=>{h=i;X=xlCols(hojas[i].R,k);};{let m=-1,b=0;hojas.forEach((s,i)=>{const x=xlCols(s.R,k),n=x.C[D[k==='part'?1:0][0]]!=null?xlFilas(k,s.R,x.C,x.hd,s.N).L.length*(1+Object.keys(x.C).length):0;if(n>m){m=n;b=i;}});pon(b);}
  const let_=i=>{let s='';for(i++;i;i=Math.floor((i-1)/26))s=String.fromCharCode(65+(i-1)%26)+s;return s;};
  const body=()=>{const R=hojas[h].R,{L:L0,fu}=xlFilas(k,R,X.C,X.hd,hojas[h].N),O=L0.map(l=>({cod:l[0],ud:l[2],l})),cap=k==='part'?partCap(O):()=>false,sinT=O.filter(x=>!cap(x)),nT=L0.length-sinT.length,L=[...new Map(sinT.map(x=>[fold(k==='part'?x.l[0]+' · '+x.l[1]:x.l[0]),x.l])).values()],rep=sinT.length-L.length,ok=X.C[k==='part'?'des':'n']!=null,sinU=k==='part'?L.filter(x=>!x[2]).length:0,eg=i=>{const v=R.slice(X.hd+1).map(l=>l[i]).find(Boolean)||'';return v.length>26?v.slice(0,25)+'…':v;};
    d.body.innerHTML=`<p class="meta">${esc(file.name)}. Tu archivo no se modifica${k==='part'?'; los precios no se guardan. Las cantidades son opcionales: elige su columna o «No está»':''}.</p>${hojas.length>1?lab('Hoja',`<select data-h>${hojas.map((s,i)=>`<option value="${i}" ${i===h?'selected':''}>${esc(s.n)}</option>`).join('')}</select>`):''}
      <div class="three e">${D.map(([f,t])=>lab(t,`<select data-c="${f}"><option value="">No está</option>${[...Array(X.N).keys()].filter(i=>i===X.C[f]||R.slice(0,400).some(l=>l[i])).map(i=>`<option value="${i}" ${i===X.C[f]?'selected':''}>${let_(i)} · ${esc((X.hd>=0&&R[X.hd][i])||eg(i)||'vacía')}</option>`).join('')}</select>`)).join('')}</div>
      ${ok?`<h4>${fnum(L.length,0)} ${T.que}</h4>${L.length?`<div class="tw"><table class="plt"><tr>${D.filter(x=>x[0]!=='cq'||X.C.cq!=null).map(x=>`<th>${x[1]}</th>`).join('')}</tr>${L.slice(0,8).map(l=>`<tr>${l.map(v=>`<td>${typeof v==='number'?fnum(v):esc(v)||'—'}</td>`).join('')}</tr>`).join('')}</table></div>${L.length>8?`<p class="meta">… y ${fnum(L.length-8,0)} más.</p>`:''}`:''}`:`<p class="venc">Elige la columna de ${k==='part'?'la partida':'la empresa'}.</p>`}
      ${fu.sin?`<p class="meta">${fnum(fu.sin,0)} fila(s) no se leen: ${k==='part'?'no tienen código o descripción (títulos, notas o líneas de medición)':'no tienen nombre'}.</p>`:''}${nT||rep?`<p class="meta">No se añaden: ${[nT&&`${fnum(nT,0)} título(s) de capítulo`,rep&&`${fnum(rep,0)} repetida(s)`].filter(Boolean).join(' y ')}.</p>`:''}${rep&&X.C.cq!=null?'<p class="venc">Si una partida sale en dos capítulos con el mismo código y nombre, la app la lleva como una sola y suma sus cantidades.</p>':''}${sinU?`<p class="venc">${fnum(sinU,0)} sin unidad en el archivo: entran, pero no se proponen al contar hasta que la tengan.</p>`:''}`;
    d.foot.innerHTML=`<button data-a="x">Cancelar</button><span style="flex:1"></span><button class="pri" data-ok ${ok&&L.length?'':'disabled'}>Añadir a la obra</button>`;};
  d.addEventListener('change',e=>{const t=e.target;if(t.dataset.h!=null)pon(+t.value);else if(t.dataset.c){const v=t.value===''?undefined:+t.value;for(const f in X.C)if(X.C[f]===v)delete X.C[f];if(v==null)delete X.C[t.dataset.c];else X.C[t.dataset.c]=v;}body();});
  d.addEventListener('click',async e=>{if(!e.target.closest('[data-ok]'))return;const {L}=xlFilas(k,hojas[h].R,X.C,X.hd,hojas[h].N);d.close();await fin(L);});body();d.showModal();}
function xlPide(k,fin){const i=document.createElement('input');i.type='file';i.accept='.xlsx,.xlsm,.csv,application/vnd.openxmlformats-officedocument.spreadsheetml.sheet,text/csv';i.style.display='none';document.body.appendChild(i);
  i.onchange=async()=>{const f=i.files[0];i.remove();if(f)await xlAbre(k,f,fin);};i.addEventListener('cancel',()=>i.remove());i.click();}
async function xlAbre(k,f,fin){let H;try{H=await xlsxRead(f);}catch(e){console.warn('excel',e);alert(`No se ha podido leer «${f.name}»: ${e.message}.`);return;}xlDlg(k,f,H,fin);}
// filas [nombre, especialidad, operarios] → empresas de la obra; las que ya existen no se repiten
async function empFilas(ob,F){const ya=new Set(),had=new Map(recs('emp').map(e=>[fold(e.n),e.id])),L=[],mal=[],vie=[],CP={},fo=fById(ob);
  for(const [n,esp='',cap=''] of F){if(!n||/^(empresas?|nombre|disciplinas?|especialidad(es)?|operarios)$/i.test(n)||ya.has(fold(n)))continue;ya.add(fold(n));const k=parseNum(cap);if(Number.isNaN(k)||k<0)mal.push(n);if(had.has(fold(n))){const i=had.get(fold(n));vie.push(i);if(k>0)CP[i]=k;continue;}
    const id=uid();if(fo&&k>0)CP[id]=k;L.push({id,k:'emp',n:n.slice(0,80),esp:esp.slice(0,60),cap:!fo&&k>0?k:null,c:PCOLORS[(recs('emp').length+L.length)%PCOLORS.length],obs:''});}
  if(L.length){await dbBatch(L.map(v=>({s:'pln',v})));await load();}const nv=await empAdd(ob,[...vie,...L.map(e=>e.id)]);await inscrPon(ob,CP);
  return `${fById(ob)?nv:L.length} empresa(s) añadidas`+(mal.length?` · operarios no válidos en ${mal.join(', ')}: quedan sin indicar`:'');}
// cantidades del contrato: {partida: cantidad} en la obra. Son opcionales; las que no se cargan quedan sin dato, no a 0
async function cqSet(ob,F){const f=fById(ob),Q={...f?.cq},N=new Map();if(!f)return 0;for(const [c,d,,q] of F)if(q>0){const k=(c?c+' · ':'')+d;N.set(k,q2((N.get(k)||0)+q));}if(!N.size)return 0;for(const [k,q] of N)Q[k]=q;await gFol([{...f,cq:Q}]);return N.size;}
/* Datos de la obra: lo que se define una vez y vale para todos sus planos. La ficha de una empresa es la misma en todas; cada obra elige las suyas */
// qué impide dar de alta una contradictoria: '' si está bien
const conMal=(ob,cod,des,ud)=>{if(!/[a-zñ]/i.test(des))return ['cd','Escribe la descripción de la partida'];if(!ud)return ['cu','Elige la unidad'];if(!cod)return '';
  if(pCN(cod+' · '+des)[0]!==cod)return ['cc','El código debe llevar algún número y no tener espacios. Ejemplo: PC-01'];
  const y=obPart(ob).find(c=>pCN(c.n)[0].toLowerCase()===cod.toLowerCase());return y?['cc',`El código ${cod} ya es de «${pN(y.n)}»`]:'';};
const conCod=ob=>'PC-'+String(1+Math.max(0,...obPart(ob).map(c=>+(/^PC-(\d+)$/i.exec(pCN(c.n)[0])?.[1]||0)))).padStart(2,'0');
const tagYa=(ob,t,yo)=>obPart(ob).find(c=>c.con?.length&&c.n!==yo&&conTag(c).toUpperCase()===t.toUpperCase())?.n;
// alta de un elemento nuevo mientras se trabaja en el plano
function conDlg(ob,o={}){return new Promise(res=>{const d=win('Elemento nuevo · contradictoria','ob');let r=null;const q=k=>d.querySelector(`[data-x=${k}]`);
  d.body.innerHTML=`<p class="meta">No estaba en el proyecto. Se guarda en ${esc(fById(ob)?.name||'la obra')}, sirve para todos sus planos y sale aparte al certificar.</p><div class="two">${lab('Código',`<input data-x="cc" value="${esc(conCod(ob))}" autocomplete="off">`)}${lab('Unidad',`<select data-x="cu"><option value="">Elige…</option>${UDS.map(u=>`<option ${u===o.ud?'selected':''}>${u}</option>`).join('')}</select>`)}</div>${lab('Descripción de la partida',`<textarea data-x="cd" rows="3" placeholder="Ej.: Válvula de corte 1 1/2&quot; en puntos altos de la red">${esc(o.des||'')}</textarea>`)}${lab('Etiqueta en el plano (corta)',`<input data-x="ct" maxlength="14" placeholder="${esc(tagSug(o.des)||'Ej.: VBDN 1½')}" autocomplete="off">`)}<p class="meta">Se lee junto a la estrella al ampliar el plano y en el PDF. Si la dejas vacía, se usa la propuesta.</p><p class="venc" data-m></p>`;
  d.foot.innerHTML='<button data-a="x">Cancelar</button><span style="flex:1"></span><button class="pri" data-ok>Crear y usar</button>';
  d.addEventListener('input',e=>{e.target.classList.remove('falta');if(e.target.dataset.x==='cd')q('ct').placeholder=tagSug(e.target.value)||'Ej.: VBDN 1½';d.querySelector('[data-m]').textContent='';});d.addEventListener('close',()=>res(r));
  d.querySelector('[data-ok]').onclick=()=>{const [c,t,u]=['cc','cd','cu'].map(k=>q(k).value.trim().replace(/\s+/g,' ')),m=conMal(ob,c,t,u);if(m){q(m[0]).classList.add('falta');q(m[0]).focus();d.querySelector('[data-m]').textContent=m[1]+'.';return;}
    const tg=q('ct').value.trim(),dt=tg&&tagYa(ob,tg);if(dt){q('ct').classList.add('falta');q('ct').focus();d.querySelector('[data-m]').textContent=`La etiqueta ${tg} ya es de «${pN(dt)}».`;return;}
    const a=catGet();partAdd(a,'',ob,null,[[c,t,u]],true);if(partAdd.enC){d.querySelector('[data-m]').textContent='Esa partida ya está en el contrato: búscala en la lista.';return;}{const x=a.find(x=>x.n===(c?c+' · ':'')+t);if(x)x.tag=tg||tagSug(t);}catSet(a);r={n:(c?c+' · ':'')+t,ud:u};d.close();};
  d.showModal();q('cd').focus();});}
async function obraDlg(ob,sec){await fresh();const f=fById(ob),d=win(esc(f?.name||'Datos de la obra'),'ob');let ab='';
  const obs=new Set([ob,...(f?descIds(ob):[])]),pls=()=>S.plans.filter(p=>f&&p.kind!=='nb'&&ancestors(p.folderId).some(a=>a.id===ob)),plts=()=>pltSort([...ancestors(ob).flatMap(a=>a.plts||[]),...S.folders.filter(a=>obs.has(a.id)).flatMap(a=>a.plts||[])],ancestors(ob).pop()?.id),detc=L=>pltSort(pls().map(plantaDe).filter(k=>k&&!L.some(t=>pltEs(k,t)))),mias=()=>catGet().filter(c=>c.obr?.some(i=>obs.has(i))).sort((a,b)=>cmpN(a.n,b.n)),usa=new Set((await allMarks()).map(m=>m.partida).filter(Boolean));
  const body=()=>{const E=empsOb(ob||''),otras=f?recs('emp').filter(e=>!E.includes(e)).sort((a,b)=>cmpN(a.n,b.n)):[],P0=mias(),esC=p=>p.con?.some(i=>obs.has(i)),P=P0.filter(p=>!esC(p)),Q=P0.filter(esC),c={cal:calC(ob||'')},t=d.body.scrollTop,L=plts(),D=detc(L),A=pls().map(p=>({p,k:plantaDe(p)})).sort((a,b)=>!!a.k-!!b.k||(a.k?pltN(a.k)-pltN(b.k):0)||cmpN(planLabel(a.p),planLabel(b.p))),sinP=A.filter(x=>!x.k).length,ab0=d.querySelector('details[data-pl]')?.open,bp=d.querySelector('[data-x=bp]')?.value||'';
    d.body.innerHTML=`<p class="meta">Se rellena una vez y sale en todos los planos de esta obra, también en los que cargues más adelante.</p>
    ${f?`<fieldset><legend>Plantas (${L.length})</legend>${L.length?`<div class="pts">${L.map(t=>{const n=A.filter(x=>pltEs(x.k,t)).length;return `<div data-pt="${esc(t)}"><span class="asa" title="Arrastra para cambiar el orden"><svg class="ic"><use href="#i-asa"/></svg></span><b>${esc(t)}</b><small>${n} plano${n===1?'':'s'}</small><button data-ptq="${esc(t)}" title="Quitar de la lista"><svg class="ic"><use href="#i-x"/></svg></button></div>`;}).join('')}</div>${L.length>1?`<p class="meta">Arrastra por las rayas para cambiar el orden.${fById(raiz())?.pord?.length?' <button data-b="pauto">Volver al orden automático</button>':''}</p>`:''}`:'<p class="meta">Los planos de la misma planta pueden compartir zonas. Escribe las plantas de la obra, separadas por comas.</p>'}
      <div class="inrow"><input data-x="plt" placeholder="Ej.: S01, P00, P01, CUB"><button data-b="plt">Añadir</button></div>${D.length?`<button data-b="pld">Añadir las de los planos: ${esc(D.join(', '))}</button>`:''}
      ${A.length?`<details data-pl ${ab0?'open':''}><summary style="padding:10px 0;cursor:pointer"><b>Planta de cada plano</b>${sinP?` <span class="venc">· ${sinP} sin planta</span>`:''}</summary>${A.map(({p,k})=>`<div class="inrow"><span style="flex:1;align-self:center">${esc(planLabel(p))} <small class="meta">${(planOf(p.id)?.regions||[]).length} zona(s)</small></span><select data-pp="${esc(p.id)}" style="width:auto;max-width:50%">${pltOpts(L,p.planta||'',plantaDe({...p,planta:''}))}</select></div>`).join('')}</details>`:''}</fieldset>`:''}
    <fieldset><legend>Empresas (${E.length})</legend>${E.map(e=>`<div class="inrow" style="align-items:center"><button class="plo" data-e="${esc(e.id)}" style="flex:1"><i style="background:${esc(e.c)}"></i><span><b>${esc(e.n)}</b><small>${esc(e.esp||'Sin especialidad')} · ${(c=>c?nf(c)+' inscritos':'inscritos sin indicar')(inscr(e.id,ob||''))}</small></span></button>${f?`<button data-eq="${esc(e.id)}" class="q" title="Quitar de esta obra"><svg class="ic"><use href="#i-x"/></svg></button>`:''}</div>`).join('')||'<p class="meta">Aún no hay empresas.</p>'}
      ${otras.length?`<details><summary style="padding:10px 0;cursor:pointer">Añadir de las que ya tienes en otras obras (${otras.length})</summary><div>${otras.map(e=>`<button data-ea="${esc(e.id)}">${esc(e.n)}</button>`).join(' ')}</div></details>`:''}
      <div class="inrow"><button data-b="nemp">Añadir a mano</button><button data-b="xe">Cargar archivo Excel</button><button data-b="pe">Pegar desde Excel</button><button data-b="te" class="lk">Descargar plantilla</button></div>${ab==='pe'?`<textarea data-x="pe" rows="4" placeholder="Empresa&#9;Especialidad&#9;Operarios"></textarea><button class="pri" data-b="peok">Añadir empresas</button>`:''}</fieldset>
    ${f?`<fieldset><legend>Partidas del contrato (${P.length})</legend>${P.length?`${P.length>12?`<input data-x="bp" value="${esc(bp)}" placeholder="Buscar en las partidas…">`:''}${P.some(p=>!p.ud)?`<p class="venc">${P.filter(p=>!p.ud).length} sin unidad: están arriba. Escríbela en tu Excel y vuelve a cargarlo.</p>`:''}<div data-lp style="max-height:240px;overflow:auto">${P.slice().sort((a,b)=>!!a.ud-!!b.ud).map(p=>`<div class="inrow"><span class="cd">${esc(pCN(p.n)[0]||'—')}</span><span style="flex:1;min-width:0">${esc(pN(p.n))}</span>${f&&ancestors(ob).pop()?`<button data-cq="${esc(p.n)}" class="lk" style="flex:0 0 auto;padding:6px 4px" title="Cantidad de contrato (opcional)">${(q=>q==null?'cantidad':fnum(q))(ancestors(ob).pop().cq?.[p.n])}</button>`:''}<small class="${p.ud?'meta':'venc'}">${esc(p.ud||'sin unidad')}</small><button data-pq="${esc(p.n)}" class="q" title="Quitar"><svg class="ic"><use href="#i-x"/></svg></button></div>`).join('')}</div>`:'<p class="meta">Carga el estado de mediciones del cliente: sus partidas saldrán al medir en cualquier plano de esta obra.</p>'}
      <div class="inrow"><button data-b="xp">Cargar archivo Excel</button><button data-b="pp">Pegar desde Excel</button><button data-b="tp" class="lk">Descargar plantilla</button></div>${ab==='pp'?`<p class="meta">En Excel, copia las columnas de código, descripción y unidad. Para las cantidades de contrato, usa «Cargar archivo Excel» o toca «cantidad» en cada partida.</p><textarea data-x="pp" rows="5" placeholder="01.02.003&#9;Conducto de chapa galvanizada&#9;m²"></textarea><button class="pri" data-b="ppok">Añadir partidas</button>`:''}</fieldset>
    <fieldset><legend>Contradictorias (${Q.length})</legend><p class="meta">Elementos nuevos que no estaban en el proyecto. Se miden igual y salen aparte al certificar.</p>${Q.length?`<div style="max-height:240px;overflow:auto">${Q.map(p=>`<div class="inrow"><span class="cd">${esc(pCN(p.n)[0]||'—')}</span><span style="flex:1">${esc(pN(p.n))}</span><button data-tg="${esc(p.n)}" class="con" title="Cambiar la etiqueta que sale en el plano">${esc(conTag(p))}</button><small class="${p.ud?'meta':'venc'}">${esc(p.ud||'sin unidad')}</small><button data-pq="${esc(p.n)}" class="q" title="Quitar"><svg class="ic"><use href="#i-x"/></svg></button></div>`).join('')}</div>`:''}
      <div class="inrow"><input data-x="cc" placeholder="${conCod(ob)}" title="Código" style="flex:0 1 110px;min-width:0"><input data-x="cd" placeholder="Partida nueva" style="flex:1;min-width:120px"><select data-x="cu" style="flex:0 0 74px"><option value="">Ud</option>${UDS.map(u=>`<option>${u}</option>`).join('')}</select><button data-b="cok">Añadir</button></div>
      <div class="inrow"><button data-b="xc">Cargar archivo Excel</button><button data-b="pc">Pegar desde Excel</button><button data-b="tc" class="lk">Descargar plantilla</button></div>${ab==='pc'?`<textarea data-x="pc" rows="4" placeholder="PC-01&#9;Compuerta no prevista&#9;ud"></textarea><button class="pri" data-b="pcok">Añadir contradictorias</button>`:''}</fieldset>`:'<p class="meta">Crea la carpeta de la obra para cargar las partidas de su contrato.</p>'}
    ${f&&!f.parentId?(m=>`<fieldset><legend>Mínimo por pieza de conducto</legend><p class="meta">Lo que se cobra como mínimo por cada pieza, según el contrato. Pon 0 si no hay mínimo.</p><div class="two">${lab('Chapa (m²)',`<input data-x="mi2" inputmode="decimal" value="${nf(m.m2)}">`)}${lab('Conducto circular (ml)',`<input data-x="mil" inputmode="decimal" value="${nf(m.ml)}">`)}</div><button data-b="min">Cambiar el mínimo</button></fieldset>`)(pzMin(ob)):''}
    ${f&&!f.parentId?(a=>`<fieldset><legend>Aislamiento de conducto</legend><p class="meta">El criterio que se acordó al empezar la obra. Vale para todos sus planos.</p><div class="two">${lab('Cómo se mide',`<select data-ai="eq"><option value="">Calculado, con la medida exterior</option><option value="1" ${a.eq?'selected':''}>Igual que la chapa (mismos m²)</option></select>`)}${lab('Cuándo se da por hecho',`<select data-ai="jun"><option value="">Con órdenes de aislamiento</option><option value="1" ${a.jun?'selected':''}>A la vez que su chapa</option></select>`)}</div></fieldset>`)(f.aisl||{}):''}
    ${f?'<fieldset><legend>Equipos para comisionado</legend><p class="meta">Sistemas, tipos de equipo y equipamiento con sus datos nominales y de diseño.</p><button data-b="eqs">Abrir la lista de equipos</button></fieldset>':''}
    <fieldset><legend>Calendario${f?'':' de los planos sin obra'}</legend><div class="wd">${[[1,'L'],[2,'M'],[3,'X'],[4,'J'],[5,'V'],[6,'S'],[0,'D']].map(([k,x])=>`<button data-w="${k}" class="${c.cal.dias.includes(k)?'on':''}">${x}</button>`).join('')}</div>${lab('Jornada (horas)',`<input data-x="jh" inputmode="decimal" value="${nf(c.cal.h)}">`)}
      <div><b>Festivos y cierres</b> <input type="date" data-x="fe" style="width:auto"> <button data-b="fe">Añadir</button>${f&&conCal().length?' <button data-b="cc">Copiar el de otra obra</button>':''}</div><div>${c.cal.fest.slice().sort().map(x=>`<button data-fq="${esc(x)}" title="Quitar">${fday(x)} <svg class="ic"><use href="#i-x"/></svg></button>`).join(' ')||'<span class="meta">Ninguno: los festivos cuentan como laborables hasta que los añadas.</span>'}</div><p class="meta">Al cambiarlo, las órdenes conservan sus fechas; se recalculan cuando las edites.</p></fieldset>`;fil();d.body.scrollTop=t;};
  const conCal=()=>S.folders.filter(a=>!a.parentId&&a.id!==ob&&a.cal?.fest?.length).sort((a,b)=>cmpN(a.name,b.name));
  const fil=()=>{const bq=d.querySelector('[data-x=bp]')?.value||'',w=fold(bq).split(/\s+/).filter(Boolean),par=new Set(w.length?partBus(bq,mias(),{}).filter(x=>x[1]<4).map(x=>x[0].n):[]);d.querySelectorAll('[data-lp] .inrow').forEach(r=>{const t=fold(r.textContent);r.style.display=w.every(x=>t.includes(x))||par.has(r.querySelector('[data-pq]')?.dataset.pq)?'':'none';});};
  d.addEventListener('input',e=>{if(e.target.dataset.x==='bp')fil();if(/^(plt|cc|cd|cu)$/.test(e.target.dataset.x))e.target.classList.remove('falta');});
  const raiz=()=>ancestors(ob).pop()?.id,ob0=raiz;
  // ordenar las plantas arrastrando: el orden se guarda en la obra y vale para todos sus planos
  d.body.addEventListener('pointerdown',e=>{const h=e.target.closest('.asa');if(!h)return;e.preventDefault();const row=h.closest('[data-pt]'),L=row.parentNode,a0=[...L.children].map(q=>q.dataset.pt).join('\n');row.classList.add('mv');
    const m=v=>{const o=[...L.querySelectorAll('[data-pt]:not(.mv)')].find(q=>{const r=q.getBoundingClientRect();return v.clientY<r.top+r.height/2;});if((o||null)!==row.nextElementSibling)L.insertBefore(row,o||null);v.preventDefault();},
      u=async v=>{document.removeEventListener('pointermove',m);document.removeEventListener('pointerup',u);document.removeEventListener('pointercancel',u);row.classList.remove('mv');const N=[...L.children].map(q=>q.dataset.pt);if(v.type==='pointercancel'||N.join('\n')===a0)return body();const i=d.querySelector('[data-x=plt]').value;await gFol([{...fById(raiz()),pord:N.map(pltK)}]);body();d.querySelector('[data-x=plt]').value=i;};
    document.addEventListener('pointermove',m,{passive:false});document.addEventListener('pointerup',u);document.addEventListener('pointercancel',u);});
  d.foot.innerHTML='<span style="flex:1"></span><button class="pri" data-a="x">Listo</button>';
  d.addEventListener('close',()=>{if(S.home)renderHome();else view();});
  d.addEventListener('change',async ev=>{if(ev.target.dataset.x==='jh'){const v=parseNum(ev.target.value);if(!(v>0&&v<=24))alert('Pon una jornada entre 0 y 24 horas.');else{const c=clone(calC(ob||''));c.h=v;await setCal(ob,c);}return body();}if(ev.target.dataset.ai){await aisSet(ob,ev.target.dataset.ai,!!ev.target.value);return body();}const s=ev.target.closest('[data-pp]');if(s){await setPlanta(s.dataset.pp,s.value);body();}});
  d.addEventListener('click',async ev=>{const b=ev.target.closest('button');if(!b||b.dataset.a)return;const x=b.dataset,v=k=>d.querySelector(`[data-x=${k}]`)?.value||'',c={cal:clone(calC(ob||''))};
    if(x.b==='eqs')return eqDlg(ob);
    if(x.b==='plt'||x.b==='pld'){const T=x.b==='pld'?detc(plts()):v('plt').split(/[,;\n]/).filter(t=>t.trim());if(!T.length){const i=d.querySelector('[data-x=plt]');i.classList.add('falta');i.focus();toast('Escribe el nombre de la planta y vuelve a pulsar Añadir');return;}const n=await pltAdd(ob,T);if(x.b==='pld'){const i=v('plt');body();d.querySelector('[data-x=plt]').value=i;}else body();toast(n===T.length?`${n} planta(s) añadidas`:`${n} añadida(s); el resto ya estaba, aunque sea con otro nombre`);return;}
    if(x.ptq){const n=pls().filter(p=>p.planta===x.ptq).length;if(n&&!confirm(`${n} plano(s) tienen puesta «${x.ptq}»: la conservan. ¿Quitarla de la lista?`))return;
      for(const a of S.folders)if((obs.has(a.id)||ancestors(ob).includes(a))&&a.plts?.includes(x.ptq)){a.plts=a.plts.filter(t=>t!==x.ptq);await dbPut('folders',a);}body();return;}
    if(x.e||x.b==='nemp'){const e=x.e?R.get(x.e):await newEmp(ob||'');if(!e)return body();empDlg(e,ob||'');const w=[...document.querySelectorAll('dialog[open]')].pop();if(w!==d)w.addEventListener('close',body);return body();}
    if(x.ea){await empAdd(ob,[x.ea]);const o=d.querySelector('[data-ea]')?.closest('details')?.open;body();const q=d.querySelector('[data-ea]')?.closest('details');if(q)q.open=!!o;return;}
    if(x.eq){const n=[...R.values()].filter(r=>r.planId&&obraOf(r.planId)===ob&&((r.asg||[]).some(a=>a.e===x.eq)||r.e===x.eq||r.emp===x.eq)).length;if(n){alert(`«${eNm(x.eq)}» aparece en ${n} orden(es), parte(s) o ruta(s) de esta obra: no se puede quitar.`);return;}
      await gFol([{...f,emps:empsOb(ob).map(e=>e.id).filter(i=>i!==x.eq)}]);body();toast('Quitada de esta obra. En las demás sigue igual');return;}
    if(x.b==='cc'){actMenu('¿De qué obra copias el calendario?',conCal().map(a=>({t:`${a.name} · ${a.cal.fest.length} festivo(s)`,fn:async()=>{await setCal(ob,clone(a.cal));body();}})));return;}
    if(x.b==='pe'||x.b==='pp'||x.b==='pc'){ab=ab===x.b?'':x.b;body();d.querySelector(`[data-x=${ab}]`)?.focus();return;}
    if(x.b==='min'){const a=parseNum(v('mi2')),l=parseNum(v('mil'));if(!(a>=0&&a<=100&&l>=0&&l<=100)||v('mi2').trim()===''||v('mil').trim()===''){alert('Escribe los dos mínimos (0 si no hay).');return;}await minSet(ob,{m2:a,ml:l});body();return;}
    if(x.b==='peok'){const t=await empFilas(ob,v('pe').split(/\r?\n/).map(l=>l.replace(/^[\t;\s]+/,'').split(/\t|;/).map(s=>s.trim())));ab='';body();toast(t);return;}
    if(x.b==='xe'){xlPide('emp',async F=>{const t=await empFilas(ob,F);body();toast(t);});return;}
    if(x.b==='xp'){xlPide('part',async F=>{const a=catGet(),n=partAdd(a,'',ob,null,F);catSet(a);const D=partAdd.dup,E=partDup(),nq=await cqSet(ob0(),F);body();toast((n?`${n} partida(s) añadidas a la obra`:'No hay partidas nuevas en el archivo')+(nq?` · ${nq} con su cantidad de contrato`:'')+E);});return;}
    if(x.cq){const q0=fById(ob0())?.cq?.[x.cq],t=await ask('Cantidad de contrato',`${pN(x.cq)}. Déjala vacía si no la quieres controlar.`,q0==null?'':nf(q0));if(t==null)return;const q=t.trim()===''?null:parseNum(t);if(q!=null&&!(q>0)){alert('Escribe una cantidad mayor que 0, o déjala vacía.');return;}const o=fById(ob0()),Q={...o.cq};if(q==null)delete Q[x.cq];else Q[x.cq]=q2(q);await gFol([{...o,cq:Q}]);body();return;}
    const con=F=>{const a=catGet(),n=partAdd(a,F?'':v('pc'),ob,null,F,true);catSet(a);ab='';body();toast((n?`${n} contradictoria(s) añadidas a la obra`:'No hay contradictorias nuevas')+partDup());};
    if(x.tg){const c=catGet().find(c=>c.n===x.tg),t=(await ask('Etiqueta en el plano',`Corta, hasta 14 letras. ${pN(x.tg)}`,conTag(c)))?.trim().slice(0,14);if(!t)return;const y=tagYa(ob,t,x.tg);if(y){alert(`La etiqueta ${t} ya es de «${pN(y)}».`);return;}const a=catGet();a.find(c=>c.n===x.tg).tag=t;catSet(a);body();return;}
    if(x.b==='xc'){xlPide('con',con);return;}if(x.b==='pcok')return con();
    if(x.b==='cok'){const m=conMal(ob,v('cc').trim(),v('cd').trim(),v('cu'));if(m){const i=d.querySelector(`[data-x=${m[0]}]`);i.classList.add('falta');i.focus();toast(m[1]);return;}return con([[v('cc').trim(),v('cd').trim().replace(/\s+/g,' '),v('cu')]]);}
    if(x.b==='te'||x.b==='tp'||x.b==='tc'){const T=XT[{te:'emp',tp:'part',tc:'con'}[x.b]];download(await xlsxMake(T.pl,x.b==='te'?'Empresas':'Partidas',T.an),T.f);return;}
    if(x.b==='pauto'){const r=fById(raiz());await gFol([{...r,pord:null}]);body();toast('Plantas en orden automático');return;}
    if(x.b==='ppok'){const a=catGet(),n=partAdd(a,v('pp'),ob);catSet(a);ab='';body();toast((n?`${n} partida(s) añadidas a la obra`:'No hay partidas nuevas en lo pegado')+partDup());return;}
    if(x.pq){if(usa.has(x.pq)&&!confirm(`«${x.pq}» está usada en marcas: la conservan, pero deja de estar en la lista de la obra. ¿Quitarla?`))return;
      catSet(catGet().map(o=>{if(o.n!==x.pq)return o;const q=o.obr.filter(i=>!obs.has(i)),k=(o.con||[]).filter(i=>!obs.has(i)),{con:_,...r}=o;return q.length||usa.has(o.n)?{...r,obr:q,...(k.length?{con:k}:{})}:null;}).filter(Boolean));{const o=fById(ob0());if(o?.cq&&x.pq in o.cq){const Q={...o.cq};delete Q[x.pq];await gFol([{...o,cq:Q}]);}}body();return;}
    if(x.w!=null){const k=+x.w,D=c.cal.dias;c.cal.dias=D.includes(k)?D.filter(i=>i!==k):[...D,k];if(!c.cal.dias.length){toast('Tiene que haber al menos un día laborable');return;}await setCal(ob,c.cal);body();return;}
    if(x.b==='fe'){const s=v('fe');if(!s)return;c.cal.fest=[...new Set([...c.cal.fest,s])];await setCal(ob,c.cal);body();return;}
    if(x.fq){c.cal.fest=c.cal.fest.filter(s=>s!==x.fq);await setCal(ob,c.cal);body();}});
  d.vig(()=>[...d.querySelectorAll('textarea,[data-x=plt]')].map(i=>i.value.trim()).join(''));body();d.showModal();
  if(sec)[...d.querySelectorAll('legend')].find(l=>l.textContent.startsWith(sec))?.scrollIntoView();}
/* Resumen: previsto frente a real */
// días de diferencia entre lo que prometió el proveedor y lo que pasó
const matTab=L=>tabT(['Material','Orden','Proveedor','>Cantidad','Previsto','Recibido','Dónde está','Estado'],L.slice().sort((a,b)=>matOk(a[1])-matOk(b[1])||(a[1].prev||'9').localeCompare(b[1].prev||'9')).map(([o,m])=>`<tr class="tap" data-mat="${esc(o.id)}|${esc(m.id)}"><td><b>${esc(m.des)}</b></td><td>${esc(o.cod)}<br><small>empieza ${fc(o.rini||o.ini)}</small></td><td>${esc(m.prov||'—')}</td><td class="n">${matQ(m)}</td><td>${fday(m.prev)||'—'}${m.prev0?`<br><small>al principio ${fday(m.prev0)}</small>`:''}</td><td>${fday(m.rec)||'—'}${(p=>m.rec&&p&&m.rec>p?`<br><small class="venc">+${lab0(p,m.rec,calO(o))} días</small>`:'')(m.prev0||m.prev)}</td><td>${esc(m.ubi||'—')}</td><td>${bad(matE(m))}</td></tr>`).join(''));
// horas que tocaban para lo que ya está hecho: comparar lo real con la orden entera a medio ejecutar engañaría
const hTocan=(o,t,q,h)=>h==null?null:o.est==='hec'?h:q>0&&t.q!=null?q2(h*t.q/q):null;
function resum(L,rep){const O=L.filter(o=>o.est!=='can'),T=O.map(o=>{const t=real(o),q=qPrev(o),h=hPrev(o);return {o,t,q,h,e:hTocan(o,t,q,h)};}),ids=new Set(O.map(o=>o.id));if(!O.length)return '<p class="plE">No hay órdenes con este filtro.</p>';
  const dv=(r,p)=>r==null||p==null||!p?'—':(r-p>0?'+':'')+fnum(r-p,1)+` h (${r-p>0?'+':''}${fnum((r-p)/p*100,0)} %)`,tb=(h,rows)=>`<div class="tw"><table class="plt"><tr>${h.map((x,i)=>`<th class="${['Categoría','Unidad','Orden','Estado','Zona','Empresa'].includes(x)?'':'n'}">${x}</th>`).join('')}</tr>${rows}</table></div>`;
  const g={};for(const x of T){const k=x.o.cat+'\u0000'+x.o.ud;(g[k]??=[]).push(x);}const s=(A,f)=>{const v=A.map(f).filter(x=>x!=null);return v.length?q2(sum(v)):null;};
  let h=`<div class="plk">${[['Órdenes',O.length+' ud'],['Terminadas',O.filter(o=>o.est==='hec').length+' ud'],['Paradas',O.filter(o=>o.est==='blo').length+' ud'],['Horas previstas',ht(s(T,x=>x.h))],['Horas asignadas',ht(s(T,x=>x.t.a))],['Horas reales',ht(s(T,x=>x.t.h))]].map(x=>`<div><small>${x[0]}</small><b>${x[1]}</b></div>`).join('')}</div>`;
  h+='<h3>Por categoría</h3>'+tb(['Categoría','Unidad','Previsto','Ejecutado','%','Horas prev.','Horas reales','Tocaban para lo hecho','Desviación','Rendimiento'],Object.entries(g).sort((a,b)=>cmpN(cat(a[0].split('\u0000')[0]).n,cat(b[0].split('\u0000')[0]).n)).map(([k,A])=>{const [c,u]=k.split('\u0000'),qp=s(A,x=>x.q),qr=s(A,x=>x.t.q),hp=s(A,x=>x.h),hr=s(A,x=>x.t.h),b=A.filter(x=>x.t.q&&x.t.h),rq=s(b,x=>x.t.q),rh=s(b,x=>x.t.h),pc=pct(qr,qp),d=A.filter(x=>x.e!=null&&x.t.h!=null),de=s(d,x=>x.e),dr=s(d,x=>x.t.h);return `<tr><td>${esc(cat(c).n)}</td><td>${esc(u)}</td><td class="n">${qt(qp)}</td><td class="n">${qt(qr)}</td><td class="n">${pc==null?'—':pc+' %'}</td><td class="n">${ht(hp)}</td><td class="n">${ht(hr)}</td><td class="n">${ht(de)}</td><td class="n">${dv(dr,de)}</td><td class="n">${rq?fnum(rh/rq,2)+' h/'+esc(u):'—'}</td></tr>`;}).join(''));
  h+='<h3>Por orden</h3>'+tb(['Orden','Estado','Previsto','Ejecutado','Horas prev.','Horas asig.','Horas reales','Tocaban para lo hecho','Desviación'],T.map(({o,t,q,h,e})=>`<tr class="tap" data-ord="${esc(o.id)}"><td><b>${esc(o.cod)}</b> ${esc(o.des||cat(o.cat).n)}</td><td>${estB(o.est)}</td><td class="n">${qt(q,o.ud)}</td><td class="n">${qt(t.q,o.ud)}</td><td class="n">${ht(h)}</td><td class="n">${ht(t.a)}</td><td class="n">${ht(t.h)}</td><td class="n">${ht(e)}</td><td class="n">${dv(t.h,e)}</td></tr>`).join(''));
  const Z={},vP=new Set(O.map(o=>o.planId)).size>1,dP=o=>vP?' · '+planLabel(S.plans.find(p=>p.id===o.planId)||{name:'plano borrado'}):'';for(const {o,t} of T){const hz=hzDe(o);for(const z of o.z){const c=t.z.get(zk(z))||{};(Z[zk(z)]??={n:zNm(z)+dP(o),L:[]}).L.push([o,z.q,c.q??null,hz.get(zk(z))??null,c.h??null,z.est]);}const c=t.z.get('');if(c)(Z['']??={n:'En varias zonas a la vez o sin zona',L:[]}).L.push([o,null,c.q,null,c.h,null]);
    for(const [k,c] of t.z)if(k&&!o.z.some(z=>zk(z)===k))(Z['?'+k]??={n:zNm({p:k.split('|')[0],r:k.split('|')[1]})+' (fuera de la orden)'+dP(o),L:[]}).L.push([o,null,c.q,null,c.h,null]);}
  h+='<h3>Por zona</h3>'+tb(['Zona','Orden','Previsto','Ejecutado','Horas prev.','Horas reales','Estado'],Object.values(Z).sort((a,b)=>cmpN(a.n,b.n)).map(x=>x.L.map(([o,q,r,hp,hr,e],i)=>`<tr>${i?'':`<td rowspan="${x.L.length}">${esc(x.n)}</td>`}<td style="white-space:nowrap">${esc(o.cod)}</td><td class="n">${qt(q,o.ud)}</td><td class="n">${qt(r,o.ud)}</td><td class="n">${ht(hp)}</td><td class="n">${ht(hr)}</td><td>${e?bad(estZ(e)):'—'}</td></tr>`).join('')).join(''));
  const pl=new Set(scP().map(p=>p.id)),DD=recs('dia').filter(x=>x.o?ids.has(x.o):!PF.cat&&!PF.est&&!PF.enc&&!PF.pl&&(!PF.emp||x.e===PF.emp)&&pl.has(x.planId)),E={};for(const x of DD){const e=E[x.e]??={p:null,a:null,r:null,np:null};const a=hA(x),r=hR(x);if(a!=null)e.a=(e.a||0)+a;if(r!=null){e.r=(e.r||0)+r;if(!x.o)e.np=(e.np||0)+r;}}
  for(const o of O)for(const a of o.asg||[]){const v=asgT(o,a);if(v!=null){const e=E[a.e||'']??={p:null,a:null,r:null,np:null};e.p=(e.p||0)+v;}}
  const DR=T.map(x=>[x.o,retr(x.o)]).filter(x=>x[1]);if(DR.length)h+=`<h3>Plazos: ${DR.filter(x=>x[1]>0).length} orden(es) con retraso</h3>`+tabT(['Orden','Fin inicial','Fin real o previsto','>Días laborables','>Horas perdidas','Causas apuntadas'],DR.sort((a,b)=>b[1]-a[1]).map(([o,n])=>{const D1=DD.filter(x=>x.o===o.id&&x.ph>0),m=uniq([...D1.map(x=>x.pm),o.bq?.mot,...(matF(o).length?['Material pendiente: '+matF(o).map(q=>q.des).join(', ')]:[])]);return `<tr class="tap" data-ord="${esc(o.id)}"><td><b>${esc(o.cod)}</b> ${esc(o.des||cat(o.cat).n)}</td><td>${fday((o.b0||o).fin)}</td><td>${fday(o.est==='hec'?o.rfin||o.fin:o.fin)}${o.est==='hec'?' ✓':''}</td><td class="n">${n>0?'+':''}${n}</td><td class="n">${D1.length?ht(q2(sum(D1.map(x=>x.ph)))):'—'}</td><td>${esc(m.join(' · ')||(n>0?'Sin causa apuntada':'—'))}</td></tr>`;}).join(''));
  const PD=DD.filter(x=>x.ph>0),hr0=sum(DD.map(hR).filter(v=>v!=null));if(PD.length){const M={};for(const x of PD){const g=M[x.pm||'Sin motivo']??={h:0,d:new Set(),e:{}};g.h+=x.ph;g.d.add(x.f);g.e[x.e]=(g.e[x.e]||0)+x.ph;}const tt=sum(PD.map(x=>x.ph));
    h+=`<h3>Horas perdidas: ${ht(q2(tt))}${hr0>0?` (${fnum(tt/(tt+hr0)*100,1)} % de las disponibles)`:''}</h3>`+tabT(['Motivo','>Horas','>Días','Empresas'],Object.entries(M).sort((a,b)=>b[1].h-a[1].h).map(([k,g])=>`<tr><td>${esc(k)}</td><td class="n">${ht(q2(g.h))}</td><td class="n">${g.d.size}</td><td>${esc(Object.entries(g.e).map(([e,v])=>`${eNm(e)} ${ht(q2(v))}`).join(' · '))}</td></tr>`).join(''));}
  const MT=O.flatMap(o=>(o.mat||[]).map(m=>[o,m]));if(MT.length)h+=`<h3>Material: ${MT.filter(x=>!matOk(x[1])).length} de ${MT.length} sin tener</h3>`+matTab(MT);
  if(Object.keys(E).length)h+='<h3>Por empresa</h3>'+tb(['Empresa','Horas prev.','Horas asig.','Horas reales','De ellas, no previstas'],Object.entries(E).sort((a,b)=>cmpN(eNm(a[0]),eNm(b[0]))).map(([k,e])=>`<tr><td>${esc(eNm(k))}</td><td class="n">${ht(e.p)}</td><td class="n">${ht(e.a)}</td><td class="n">${ht(e.r)}</td><td class="n">${ht(e.np)}</td></tr>`).join(''));
  const av=[],l=f=>T.filter(f).map(x=>esc(x.o.cod)).join(', '),n1=l(x=>x.q==null),n2=l(x=>x.h==null),n3=l(x=>x.t.sin),n4=l(x=>x.t.otra),n5=l(x=>!x.o.asg?.some(a=>a.e)),n6=l(x=>x.q!=null&&x.t.q>x.q*(x.o.ud==='ud'?1:1.01)+.005),n7=l(x=>x.o.z.some(z=>z.q==null)&&x.q!=null);
  if(n1)av.push(`<b>Sin cantidad prevista:</b> ${n1}`);if(n7)av.push(`<b>Con alguna zona sin cantidad:</b> ${n7}`);if(n2)av.push(`<b>Sin horas previstas:</b> ${n2}`);if(n5)av.push(`<b>Sin empresa:</b> ${n5}`);if(n3)av.push(`<b>Avances sin medir (página sin calibrar o equipos sin contar):</b> ${n3}`);if(n4)av.push(`<b>Con cantidades en las dos vías (solo cuenta una):</b> ${n4}`);if(n6)av.push(`<b>Ejecutado por encima de lo previsto:</b> ${n6}`);
  return h+(av.length?`<h3>Sin asignar o por revisar</h3><p>${av.join('<br>')}</p><p class="meta">Lo que falta no se suma ni se da por 0.</p>`:'');}

/* ---------- Informes ---------- */
async function plImg(ms){return ms.length?(await planImages(ms)):'';}
const repBar=()=>'<div class="rep-bar"><button class="pri" onclick="repPdf()">Guardar PDF</button><button class="noios" onclick="print()">Imprimir</button><button onclick="closeReport()">Cerrar</button></div>';
function showRep(h,mod,ids){S.repN={mod,ids:ids.length?ids:[S.plan?.id].filter(Boolean)};const Q=$('#report');Q.innerHTML=h;document.body.classList.add('rep');Q.scrollTop=0;}
const zMark=(z,n,c,nm)=>{const r=zReg(z);if(!r)return null;const i=inner(r.polys[0]);return {id:'z'+z.r,mod:'pln',planId:z.p,page:r.page,n,name:nm??r.name,x:i.x,y:i.y,strokes:r.polys,geom:'lasso',col:c,photos:[]};};
async function repPln(){await fresh();toast('Generando informe…');const L=ords(),ps=uniqL(L.flatMap(o=>o.z.map(z=>z.p))),D0=ps.filter(p=>planOf(p));const Z=new Map();L.filter(o=>o.est!=='can').forEach(o=>o.z.forEach(z=>{if(!Z.has(zk(z)))Z.set(zk(z),[z,[]]);Z.get(zk(z))[1].push(o);}));
  const f=[PF.pl,PF.cat&&cat(PF.cat).n,PF.emp&&eNm(PF.emp),PF.enc,PF.est&&EST[PF.est][0],PF.q].filter(Boolean).join(' · ');
  let h=repBar()+`<h1>Planificación y producción</h1><div><b>Ámbito:</b> ${esc(PF.sc==='plan'?planLabel(S.plan):PF.sc==='obra'?folderPath(obraOf(S.plan?.id))||'Sin obra':'Todas las obras')}${f?` &nbsp; <b>Filtro:</b> ${esc(f)}`:''} &nbsp; <b>Generado:</b> ${fdate(Date.now())}</div>${resum(L,true)}`;
  h+='<h2>Programa</h2>'+sumTable(L.map(o=>`<tr><td><b>${esc(o.cod)}</b></td><td>${esc(o.des||cat(o.cat).n)}</td><td>${esc(o.z.map(zNm).join(', ')||'—')}</td><td>${fday(o.ini)||'—'}</td><td>${fday(o.fin)||'—'}</td><td>${fday(o.rini)||'—'}</td><td>${fday(o.rfin)||'—'}</td><td>${esc((o.asg||[]).map(a=>`${eNm(a.e)} (${nf(a.n)||'?'} op.)`).join(', ')||'Sin asignar')}</td></tr>`).join(''),['Orden','Trabajo','Zonas','Inicio prev.','Fin prev.','Inicio real','Fin real','Empresa']);
  const W=avisos(L);if(W.length){const A=W.filter(w=>w.t!=='zon'),C=W.filter(w=>w.t==='zon'),li=X=>X.map(w=>`<div>${w.m}</div>`).join('');h+='<h2>Avisos</h2>'+(A.length?`<h3>Por resolver (${A.length})</h3>${li(A)}`:'<p>Nada por resolver.</p>')+(C.length?`<h3>Trabajos que coinciden en la misma zona (${C.length})</h3>${li(C)}`:'');}
  h+=await plImg([...Z.values()].map(([z,O])=>zMark(z,O.map(o=>cat(o.cat).cod).filter((x,i,a)=>a.indexOf(x)===i).slice(0,1)[0],cat(O[0].cat).c)).filter(Boolean));showRep(h,'Planificación',D0);}
// estado de una parada: el que se ha puesto a mano y, si sigue «Pendiente», el que ya tienen sus trabajos en esa zona
const parEst=x=>{if(x.est&&x.est!=='pen')return x.est;const L=(x.ots||[]).map(k=>R.get(k)).filter(Boolean).map(o=>o.z.find(q=>zk(q)===zk(x.z))?.est||'pen');return !L.length?'pen':L.every(e=>e==='hec')?'hec':L.includes('blo')?'blo':L.some(e=>e==='eje'||e==='hec')?'eje':'pen';};
const rutFin=t=>t.fin||t.par.reduce((a,x)=>x.f&&x.f>a?x.f:a,'');
async function repRut(t){toast('Generando hoja…');const NS={};t.par.forEach((x,i)=>{if(x.z)(NS[zk(x.z)]??=[]).push(i+1);});const pr=t.par.map((x,i)=>x.z?(m=>m&&{...m,n:NS[zk(x.z)][0],name:`${NS[zk(x.z)].length>1?'('+NS[zk(x.z)].join(', ')+') ':''}${m.name}`})(zMark(x.z,i+1,emp(t.emp)?.c||'#7c3aed')):null),ms=pr.filter((m,i)=>m&&NS[zk(t.par[i].z)][0]===i+1);
  if(t.pts?.length)ms.unshift({id:'r',mod:'pln',planId:t.planId,page:t.page,n:'▶',name:'Inicio',x:t.pts[0].x,y:t.pts[0].y,strokes:[t.pts],geom:'stroke',col:'#7c3aed',photos:[]});
  let h=repBar()+`<h1>${/^hoja de ruta/i.test(t.n)?'':'Hoja de ruta: '}${esc(t.n)}</h1><div><b>Fechas:</b> ${t.ini?fday(t.ini)+(rutFin(t)>t.ini?' a '+fday(rutFin(t)):''):'sin fecha'} &nbsp; <b>Empresa:</b> ${esc(eNm(t.emp))}${t.cua?` &nbsp; <b>Cuadrilla:</b> ${esc(t.cua)}`:''} &nbsp; <b>Operarios:</b> ${nf(t.ops)||'—'}</div>${t.obs?`<p>${esc(t.obs)}</p>`:''}`;
  h+=sumTable(t.par.map((x,i)=>`<tr><td class="n"><b>${i+1}</b></td><td>${esc(zNm(x.z))}</td><td>${(x.ots||[]).map(k=>R.get(k)).filter(Boolean).map(o=>{const z=o.z.find(q=>zk(q)===zk(x.z));return `${esc(o.cod)} ${esc(o.des||cat(o.cat).n)}${z?.q!=null?`: ${qt(z.q,o.ud)}`:''}`;}).join('<br>')||'—'}</td><td>${esc(x.ins||'')}</td><td>${fday(x.f)||'—'}</td><td>${ZE[parEst(x)]?.[0]||''}</td></tr>`).join(''),['Nº','Zona','Trabajos','Instrucciones','Fecha','Estado']);
  h+=await plImg(ms);showRep(h,`Hoja de ruta ${t.emp?eNm(t.emp):''}`.trim(),uniqL([t.planId,...t.par.map(x=>x.z?.p)]).filter(planOf));}
async function csv(k,X,nom){await fresh();const L=ords(),q=v=>'"'+(typeof v==='number'?nf(q2(v)):String(v??'')).replace(/"/g,'""').replace(/^([=+@-])(?!\d)/,"'$1")+'"';let rows;
  if(k==='csvh'){const I=new Set(L.map(o=>o.id)),pl=new Set(scP().map(p=>p.id));rows=[['Fecha','Empresa','Orden','Trabajo','Zona','Operarios asignados','Horas/operario asignadas','Horas asignadas','Operarios reales','Horas/operario reales','Horas reales','Horas perdidas','Motivo de las horas perdidas','Cantidad','Unidad','Observaciones'],...(X||recs('dia').filter(x=>x.o?I.has(x.o):pl.has(x.planId))).sort((a,b)=>a.f<b.f?-1:1).map(x=>{const o=R.get(x.o);return [fday(x.f),eNm(x.e),o?.cod||'(no previsto)',o?o.des||cat(o.cat).n:x.des,zsNm(x,99)||(o?'Toda la orden':''),x.n,x.h,hA(x),x.rn,x.rh,hR(x),x.ph,x.pm,x.q,o?.ud||'',x.obs];})];}
  else rows=[['Orden','Categoría','Descripción','Estado','Zona','Estado de la zona','Empresa','Encargado','Inicio previsto','Fin previsto','Inicio real','Fin real','Unidad','Cantidad prevista zona','Cantidad ejecutada zona','Horas previstas zona','Horas reales zona','Horas previstas orden','Horas reales orden','Observaciones'],...L.flatMap(o=>{const t=real(o),c=t.z.get(''),Q=[...o.z,...(c?[null]:[]),...(o.z.length||c?[]:[undefined])];return Q.map((z,i)=>{const x=z===null?c:t.z.get(zk(z))||{};return [o.cod,cat(o.cat).n,o.des,EST[o.est][0],z===null?'Sin asignar a una zona':z?zNm(z):'Sin zonas',z?estZ(z.est)[0]:'',(o.asg||[]).map(a=>eNm(a.e)).join(' + '),o.enc,fday(o.ini),fday(o.fin),fday(o.rini),fday(o.rfin),o.ud,z?.q,x.q,z?.h,x.h,i?null:hPrev(o),i?null:t.h,i?'':o.obs];});})];
  await shareFile(new Blob(['\ufeff'+rows.map(r=>r.map(q).join(';')).join('\r\n')],{type:'text/csv'}),fName(nom||(k==='csvh'?'Planificación-Horas':'Planificación'),!X&&uniqL(L.map(o=>o.planId)).filter(planOf).length?uniqL(L.map(o=>o.planId)).filter(planOf):[S.plan?.id].filter(Boolean),'csv'),'text/csv');}
// apartado para el parte de Seguimiento: solo aparece si hay partes de cuadrilla en esas fechas
function daily(d0,d1,sc){const ids=sc==='all'?null:new Set(sc==='p'?[S.plan?.id]:S.plans.filter(p=>ancestors(p.folderId).some(f=>f.id===sc.slice(2))).map(p=>p.id)),L=recs('dia').filter(x=>x.f>=d0&&x.f<=d1&&(!ids||ids.has(x.planId))).sort((a,b)=>a.f<b.f?-1:1);if(!L.length)return '';
  const r=L.map(hR).filter(v=>v!=null),a=L.map(hA).filter(v=>v!=null);return '<h2>Cuadrillas y horas</h2>'+sumTable(L.map(x=>{const o=R.get(x.o);return `<tr><td>${fday(x.f)}</td><td>${esc(eNm(x.e))}</td><td>${o?esc(o.cod+' '+(o.des||cat(o.cat).n)):esc(x.des)+' (no previsto)'}</td><td>${esc(zsNm(x,9)||(o?'Toda la orden':'—'))}</td><td class="n">${ht(hA(x))}</td><td class="n">${ht(hR(x))}</td><td class="n">${qt(x.q,o?.ud)}</td><td>${esc([perT(x),x.obs].filter(Boolean).join('. '))}</td></tr>`;}).join('')+`<tr class="sub"><td colspan="4">Total</td><td class="n">${ht(a.length?sum(a):null)}</td><td class="n">${ht(r.length?sum(r):null)}</td><td></td><td></td></tr>`,['Fecha','Empresa','Trabajo','Zona','Asignadas','Reales','Cantidad','Observaciones']);}

/* ---------- Subplano: qué zonas se han trabajado cada día y con qué personal ----------
   No guarda nada propio: lee y escribe los partes de cuadrilla (dia), los mismos de Recursos, Seguimiento y Resumen */
const SB={per:'d',dim:localStorage.getItem('plDim')!=='0'};
const jor=h=>h==null?'—':fnum(h/(calC().h||8),1);
function subR(){const s=VW.d;if(SB.per==='s')return [lunes(s),addD(lunes(s),6)];if(SB.per==='m'){const a=s.slice(0,8)+'01',b=addD(addD(a,31).slice(0,8)+'01',-1);return [a,b];}if(SB.per==='t'){const F=recs('dia').filter(aquiD).map(x=>x.f).sort();return [F[0]||s,F[F.length-1]||s];}return [s,s];}
const aquiD=x=>{const L=zsOf(x);return L.length?L.some(z=>z.p===S.plan?.id):x.planId===S.plan?.id;},trab=x=>hR(x)!=null||x.q!=null;
const subL=()=>{const [a,b]=subR();return recs('dia').filter(x=>x.f>=a&&x.f<=b&&aquiD(x)).sort((p,q)=>p.f<q.f?-1:p.f>q.f?1:cmpN(eNm(p.e),eNm(q.e)));};
// por zona: días distintos, horas que se le pueden atribuir y si además tiene horas compartidas sin repartir
function subZ(L){const M=new Map();for(const x of L)for(const z of zsOf(x)){const k=zk(z);let g=M.get(k);if(!g)M.set(k,g={z,d:new Set(),h:null,comp:false,e:new Set(),L:[],real:false});g.L.push(x);g.e.add(x.e);if(!trab(x))continue;g.real=true;g.d.add(x.f);const v=hDe(x,z);if(v!=null)g.h=(g.h||0)+v;else if(hR(x)!=null)g.comp=true;}return M;}
const zH=g=>g.h==null?(g.comp?'horas compartidas':'—'):ht(q2(g.h))+(g.comp?' + compartidas':'');
function drawSub(W,H,A){const M=subZ(subL()),mx=Math.max(1,...[...M.values()].map(g=>g.d.size)),dia=SB.per==='d';
  for(const r of S.plan.regions||[]){if(r.page!==S.page)continue;const g=M.get(S.plan.id+'|'+r.id),s=SEL.has(r.id),e=el('g',{class:'mk plz'}),c=!g?'#94a3b8':dia?emp([...g.e][0])?.c||'#ea580c':'#c2410c';
    r.polys.forEach(P=>e.appendChild(el('polygon',{points:A(P),fill:s?'#facc15':c,'fill-opacity':s?.5:!g?.1:!g.real?.12:dia?.5:.2+.5*g.d.size/mx,stroke:s?'#a16207':c,'stroke-width':s?5:g?3.5:1.5,...(g&&!g.real||!g?{'stroke-dasharray':'8 5'}:{})})));
    const P=r.polys[0],B=bbox(P),w=(B[2]-B[0])*W,h=(B[3]-B[1])*H,n=inner(P);if(w>34&&h>14){const fit=t=>t.length*7>w*1.15?t.slice(0,Math.max(3,Math.floor(w*1.15/7)-1))+'…':t,T2=[];
      if(g&&h>34){if(!g.real)T2.push(g.L.every(x=>x.ph>0)?'parados':'previsto');else if(dia)T2.push(g.L.filter(trab).map(x=>`${nf(x.rn)||'?'} op.`).join(' + ')+(g.h!=null?' · '+ht(q2(g.h)):''));else T2.push(`${g.d.size} d${g.h!=null?' · '+ht(q2(g.h)):''}`);if(h>54)T2.push([...g.e].map(eNm).join(' + '));}
      const f2=t=>t.length*5.8>w*1.1?t.slice(0,Math.max(4,Math.floor(w*1.1/5.8)-1))+'…':t,y=n.y*H+4-T2.length*7;e.appendChild(label(n.x*W,y,fit(w>70?r.name:r.cod||r.name),g?'#0f172a':'#64748b'));T2.forEach((t,i)=>e.appendChild(label(n.x*W,y+14*(i+1),f2(t),'#7c2d12',11)));}
    const go=()=>{s?SEL.delete(r.id):SEL.add(r.id);bar();drawMarks();};e._open=go;e.addEventListener('click',ev=>{ev.stopPropagation();if(Date.now()-(S.mkO||0)>700)go();});ov.appendChild(e);}}
function subBar(){const b=$('#plBar'),n=SEL.size;b.style.display=n?'flex':'none';if(n)b.innerHTML=`<b>${n} zona(s)</b><button data-t="sbAdd" class="pri">Personal del ${fc(VW.d)}</button>${n===1?'<button data-t="sbFic">Ficha</button>':''}<button data-t="sbOff">✕</button>`;}
const subNew=zs=>diaDlg(newDia({f:VW.d,e:emp(localStorage.getItem('plEmp'))?localStorage.getItem('plEmp'):'',rh:calC().h,zs:zs.map(z=>({...z,h:null}))}),()=>{SEL.clear();redrawAll();},true);
function subDo(k){const zs=[...SEL].map(r=>({p:S.plan.id,r})).filter(zReg);if(k==='sbOff'){SEL.clear();bar();drawMarks();}if(k==='sbAdd')subNew(zs);if(k==='sbFic'&&zs[0]){SEL.clear();bar();zoneDlg(S.plan,zReg(zs[0]));}}
const subT=()=>{const [a,b]=subR();return SB.per==='d'?D(a).toLocaleDateString('es-ES',{weekday:'long',day:'numeric',month:'long'}):SB.per==='m'?D(a).toLocaleDateString('es-ES',{month:'long',year:'numeric'}):`${fday(a)} a ${fday(b)}`;};
// tablas del panel y del informe: las mismas cuentas en los dos sitios
function subTot(L){const s=(A,f)=>{const v=A.map(f).filter(x=>x!=null);return v.length?q2(sum(v)):null;},E={};for(const x of L)(E[x.e]??=[]).push(x);const hr=s(L,hR);
  return {hr,ha:s(L,hA),dias:new Set(L.filter(trab).map(x=>x.f)).size,Z:[...subZ(L).values()].sort((a,b)=>cmpN(zNm(a.z),zNm(b.z))),pend:L.filter(x=>!trab(x)&&!(x.ph>0)),sinZ:L.filter(x=>trab(x)&&!zsOf(x).length),
    E:Object.entries(E).map(([k,A])=>({k,a:s(A,hA),r:s(A,hR),d:new Set(A.filter(trab).map(x=>x.f)).size})).sort((a,b)=>cmpN(eNm(a.k),eNm(b.k)))};}
const tabT=(h,rows)=>`<div class="tw"><table class="plt"><tr>${h.map(x=>`<th class="${x[0]==='>'?'n':''}">${x.replace(/^>/,'')}</th>`).join('')}</tr>${rows}</table></div>`;
const subE=t=>tabT(['Empresa','>Horas','>Jornadas'],t.E.map(e=>`<tr><td><i class="dt" style="background:${esc(emp(e.k)?.c||'#94a3b8')}"></i>${esc(eNm(e.k))}</td><td class="n">${ht(e.r)}</td><td class="n">${jor(e.r)}</td></tr>`).join('')+(t.E.length>1?`<tr><td><b>Total</b></td><td class="n"><b>${ht(t.hr)}</b></td><td class="n"><b>${jor(t.hr)}</b></td></tr>`:''));
const subDias=L=>{const F=uniqL(L.map(x=>x.f)).sort();return tabT(['Día','Empresas','>Zonas','>Horas','>Jornadas'],F.map(f=>{const A=L.filter(x=>x.f===f),t=subTot(A);return `<tr class="tap" data-sd="${f}"><td>${dw(f)} ${fc(f)}</td><td>${esc(uniqL(A.map(x=>eNm(x.e))).join(', '))}</td><td class="n">${t.Z.filter(z=>z.real).length}</td><td class="n">${ht(t.hr)}</td><td class="n">${jor(t.hr)}</td></tr>`;}).join(''));};
const subZT=t=>tabT(['Zona','>Días','>Horas','Empresas'],t.Z.map(g=>`<tr><td>${esc(zNm(g.z))}</td><td class="n">${g.real?g.d.size:'previsto'}</td><td class="n">${zH(g)}</td><td>${esc([...g.e].map(eNm).join(', '))}</td></tr>`).join(''));
function subView(){const on=S.mod==='pln'&&VW.v==='sub'&&!S.home&&!!S.plan,was=document.body.classList.contains('plsub'),P=$('#plSub');document.body.classList.toggle('plsub',on);document.body.classList.toggle('pldim',on&&SB.dim);
  if(on!==was&&S.pdf)setTimeout(fit,30);if(!on){P.innerHTML='';return;}
  const L=subL(),t=subTot(L),dia=SB.per==='d',[a,b]=subR(),nz=(S.plan.regions||[]).length,otros=recs('dia').filter(x=>x.f>=a&&x.f<=b&&!aquiD(x)&&obraOf(x.planId)===obraOf(S.plan.id)),oh=otros.map(hR).filter(v=>v!=null),sc=P.scrollTop;
  P.innerHTML=`<div class="seg3">${[['d','Día'],['s','Semana'],['m','Mes'],['t','Total']].map(([k,n])=>`<button data-sp="${k}" class="${SB.per===k?'on':''}">${n}</button>`).join('')}</div>
    ${SB.per==='t'?'':`<div class="inrow sbd"><button data-sn="-1">‹</button><input type="date" data-sday value="${VW.d}"><button data-sn="1">›</button><button data-sn="0">Hoy</button></div>`}<h3>${esc(subT())}${dia&&!isWD(VW.d)?' · no laborable':''}</h3>
    ${nz?'':'<p class="venc">Este plano aún no tiene zonas. Dibújalas primero en «Plano».</p>'}
    <div class="plk">${[['Horas reales',ht(t.hr)],['Jornadas',jor(t.hr)],[dia?'Zonas trabajadas':'Días trabajados',dia?t.Z.filter(g=>g.real).length:t.dias]].map(x=>`<div><small>${x[0]}</small><b>${x[1]}</b></div>`).join('')}</div>
    ${dia?`<div class="sbb"><button data-s1="new">＋ Personal sin zona</button><button data-s1="prev">⧉ Copiar el último día</button>${t.pend.some(x=>hA(x)!=null)?`<button class="pri" data-s1="ok">✓ Confirmar lo asignado (${t.pend.filter(x=>hA(x)!=null).length})</button>`:''}</div>
      ${L.map(x=>{const o=R.get(x.o);return `<button class="plo" data-sx="${esc(x.id)}"><i style="background:${esc(emp(x.e)?.c||'#94a3b8')}"></i><span><b>${esc(eNm(x.e))}</b> ${hR(x)!=null?`${nf(x.rn)} × ${nf(x.rh)} h = ${ht(hR(x))}`:x.ph>0?'':`<em class="venc">asignado ${ht(hA(x))}, sin confirmar</em>`}${x.ph>0?`<small class="venc">${esc(perT(x))}</small>`:''}<small>${o?esc(o.cod+' '+(o.des||cat(o.cat).n)):x.o?'(orden borrada)':esc(x.des)}</small><small>${esc(zsNm(x)||'Sin zona')}</small></span></button>`;}).join('')||(nz?'<p class="meta">Nada apuntado. Toca en el plano las zonas trabajadas y pulsa «Personal».</p>':'')}`:''}
    ${L.length?`${dia?'':`<h4>Por día</h4>${subDias(L)}`}<h4>Por empresa</h4>${subE(t)}${dia?'':`<h4>Por zona</h4>${subZT(t)}`}${t.sinZ.length?`<div class="meta">${t.sinZ.length} parte(s) sin zona: ${ht((v=>v.length?q2(sum(v)):null)(t.sinZ.map(hR).filter(v=>v!=null)))}.</div>`:''}<div class="meta">Jornadas = horas ÷ ${nf(calC().h)} h.</div>`:''}
    ${otros.length?`<div class="meta">En otros planos de la obra hay ${otros.length} parte(s) más${oh.length?` (${ht(q2(sum(oh)))})`:''}, no sumados aquí.</div>`:''}
    <div class="sbb"><button data-s1="pdf">Informe (PDF)</button><button data-s1="csv">Excel (CSV)</button></div><label class="pki"><input type="checkbox" data-s1="dim" ${SB.dim?'checked':''}><span>Atenuar el plano para ver las zonas</span></label>`;P.scrollTop=sc;}
async function subAct(k){const L=subL();
  if(k==='new')return subNew([]);if(k==='dim'){SB.dim=!SB.dim;localStorage.setItem('plDim',SB.dim?'1':'0');view();return;}
  if(k==='pdf'||k==='csv'){if(!L.length){toast('No hay partes en estas fechas');return;}if(k==='csv')return csv('csvh',L,'Subplano');return repSub(L);}
  if(k==='prev'){const F=recs('dia').filter(x=>x.f<VW.d&&aquiD(x)).map(x=>x.f).sort().pop();if(!F){toast('No hay días anteriores con partes');return;}
    const N=[];for(const x of recs('dia').filter(x=>x.f===F&&aquiD(x))){const n=x.rn??x.n,h=x.rh??x.h;if(!(n>0&&h>0)||x.o&&!vivo(R.get(x.o)||{est:'can'}))continue;const y=newDia({f:VW.d,e:x.e,o:x.o,des:x.des,planId:x.planId,n,h,zs:zsOf(x).filter(zReg).map(z=>({p:z.p,r:z.r,nm:zNm(z),h:null}))});y.z=y.zs.length===1?{p:y.zs[0].p,r:y.zs[0].r,nm:y.zs[0].nm}:null;if(!recs('dia').some(q=>mismo(q,y))&&!N.some(q=>mismo(q,y)))N.push(y);}
    if(!N.length){toast(`No hay nada nuevo que copiar del ${fday(F)}`);return;}await put(...N);redrawAll();toast(`${N.length} cuadrilla(s) del ${fday(F)} copiadas como asignadas: revísalas y confirma`);return;}
  if(k==='ok'){if(VW.d>today()){toast('Es una fecha futura: aún no se puede confirmar');return;}const A=L.filter(x=>!trab(x)&&!(x.ph>0)&&hA(x)!=null);if(!confirm(`¿Dar por real lo asignado en ${A.length} parte(s)? Son ${fnum(q2(sum(A.map(hA))))} h.`))return;
    const O=new Map(),ops=A.map(x=>{const y={...clone(x),rn:x.n,rh:x.h};if(R.has(y.o)){if(!O.has(y.o))O.set(y.o,clone(R.get(y.o)));ordDia(O.get(y.o),y,null);}return {s:'pln',v:y};});for(const [id,o] of O){hist(o,R.get(id));ops.push({s:'pln',v:o});}await dbBatch(ops);redrawAll();toast(`${A.length} parte(s) confirmados`);}}
async function repSub(L){toast('Generando informe…');const t=subTot(L),dia=SB.per==='d',mx=Math.max(1,...t.Z.map(g=>g.d.size));
  let h=repBar()+`<h1>Subplano ${dia?'diario':'de producción'}: ${esc(subT())}</h1><div><b>Plano:</b> ${esc(planLabel(S.plan))} &nbsp; <b>Generado:</b> ${fdate(Date.now())}</div><div class="plk">${[['Horas reales',ht(t.hr)],['Jornadas (÷ '+nf(calC().h)+' h)',jor(t.hr)],['Zonas trabajadas',t.Z.filter(g=>g.real).length],['Días',t.dias]].map(x=>`<div><small>${x[0]}</small><b>${x[1]}</b></div>`).join('')}</div>`;
  h+=`<h2>Por empresa</h2>${subE(t)}`+(dia?'':`<h2>Por día</h2>${subDias(L)}`)+(t.Z.length?`<h2>Por zona</h2>${subZT(t)}`:'');
  h+='<h2>Partes</h2>'+sumTable(L.map(x=>{const o=R.get(x.o);return `<tr><td>${fday(x.f)}</td><td>${esc(eNm(x.e))}</td><td>${o?esc(o.cod+' '+(o.des||cat(o.cat).n)):esc(x.des||'(orden borrada)')}</td><td>${esc(zsNm(x,99)||'Sin zona')}</td><td class="n">${nf(x.rn)||'—'}</td><td class="n">${nf(x.rh)||'—'}</td><td class="n">${ht(hR(x))}</td><td>${esc([perT(x),x.obs].filter(Boolean).join('. '))}</td></tr>`;}).join(''),['Fecha','Empresa','Trabajo','Zonas','Operarios','Horas/op.','Horas','Observaciones']);
  if(t.pend.length)h+=`<p><b>Sin confirmar:</b> ${t.pend.length} parte(s) solo asignados; no suman como horas reales.</p>`;if(t.Z.some(g=>g.comp))h+='<p>«Horas compartidas»: la cuadrilla estuvo en varias zonas y no se repartieron. Cuentan una sola vez en los totales.</p>';
  if(!dia)h+='<p>En el plano, el número de cada zona son los días que se ha trabajado en ella.</p>';else h+='<p>En el plano, cada zona lleva el color de su empresa; «+» = más de una empresa.</p>';
  h+=await plImg(t.Z.filter(g=>g.real&&g.z.p===S.plan.id).map(g=>zMark(g.z,dia?[...g.e].length>1?'+':'●':g.d.size,dia?emp([...g.e][0])?.c||'#ea580c':g.d.size>mx/2?'#c2410c':'#f59e0b')).filter(Boolean));showRep(h,'Subplano',[S.plan.id]);}

/* ---------- Navegación del módulo ---------- */
// tres pestañas; lo de uso ocasional, en «Más». Por dentro las vistas son las de siempre
const TABS=[['plano','Plano',['plano']],['tra','Trabajos',['ord','cal','mat'],[['ord','Lista'],['cal','Calendario'],['mat','Materiales']]],['per','Personal',['sub','rec'],[['sub','En el plano'],['rec','Día a día']]]];
const MAS=[['res','Resumen e informes'],['rut','Rutas'],['emp','Empresas'],['uni','Unidades (zonas agrupadas)'],['zcp','Copiar las zonas de otro plano de esta planta'],['cfg','Ajustes: calendario, categorías y colores']];
const masK=()=>VW.v==='res'||VW.v==='rut'?VW.v:VW.v==='rec'&&VW.rec!=='dia'?VW.rec:'',tabK=()=>masK()?'mas':TABS.find(t=>t[2].includes(VW.v))[0];
function irTab(k){if(k==='mas')return actMenu('Más',MAS.map(([q,t])=>({t:(q===masK()?'● ':'')+t,fn:()=>irTab(q)})));
  if(k==='zcp')return copyZ();
  if(['emp','uni','cfg'].includes(k)){VW.rec=k;return go('rec');}if(k==='rec')VW.rec='dia';
  const T0=TABS.find(t=>t[0]===k);if(T0&&k!=='plano'){k=localStorage.getItem('plV_'+k);if(!T0[2].includes(k))k=T0[2][0];if(k==='rec')VW.rec='dia';}
  const T1=TABS.find(t=>t[2].includes(k));if(T1)localStorage.setItem('plV_'+T1[0],k);
  if(k==='sub'&&!S.plan){VW.rec='dia';k='rec';}return go(k);}
function nav(){const n=$('#plNav'),p=S.mod==='pln',o=S.mod==='seg'&&act();n.style.display=p||o?'flex':'none';n.classList.toggle('ot',!p);
  const tk=tabK(),mk=masK(),sv=TABS.find(t=>t[0]===tk)?.[3];
  if(p)n.innerHTML=TABS.map(([k,t])=>`<button data-tab="${k}" class="${tk===k?'on':''}">${t}</button>`).join('')+`<button data-tab="mas" class="${mk?'on':''}">⋯ ${mk?MAS.find(x=>x[0]===mk)[1].split(/[:(]/)[0].trim():'Más'}</button>`+(sv?`<span class="sp"></span><span class="seg3">${sv.map(([k,t])=>`<button data-tab="${k}" class="${VW.v===k?'on':''}">${t}</button>`).join('')}</span>`:'')+(VW.v==='plano'?`<span class="sp"></span>${[['pl-rec','▭ Zona'],['pl-pol','⬠ Zona libre'],...((S.plan?.regions||[]).some(r=>r.page===S.page)?[['pl-edi','Ajustar']]:[])].map(([m,t])=>`<button data-m="${m}" class="${S.mode===m?'on':''}">${t}</button>`).join('')}<button data-m="sel" class="${selOn?'on':''}">Seleccionar</button><button data-m="lay">${{cat:'Categoría',est:'Estado',emp:'Empresa',tip:'Tipo'}[lay.col]}${lay.day?' · '+fc(lay.day):''}</button>`:'');
  else if(o){const t=real(o),q=qPrev(o);n.innerHTML=`<b>${esc(o.cod)}</b><span class="ell">${esc(o.des||cat(o.cat).n)} · ${aqui(o)?`${o.z.length} zona(s)`:'<b class="venc">sin zonas en este plano: lo que marques no se vincula</b>'} · ${qt(t.q,o.ud)} de ${qt(q,o.ud)} · ${ht(t.h)} de ${ht(hPrev(o))}</span><button data-s="par">Horas</button><button data-s="zon">✓ Zonas</button><button data-s="ord">Ver orden</button><button data-s="off">✕ Salir</button>`;}else n.innerHTML='';}
// si la app se queda abierta de un día para otro, lo que estaba en «hoy» pasa al día nuevo
let HOY=today();
function view(){if(HOY!==today()){if(VW.d===HOY)VW.d=today();HOY=today();}VW.over=S.mod==='pln'&&!['plano','sub'].includes(VW.v)&&!S.home;subView();document.body.classList.toggle('plv',VW.over);nav();bar();const P=$('#plv');if(!VW.over){P.innerHTML='';return;}const k=P.dataset.v===VW.v+VW.cal+VW.rec,t=P.scrollTop,g=P.querySelector('.gs')?.scrollLeft;P.innerHTML=VIEWS[VW.v]();P.dataset.v=VW.v+VW.cal+VW.rec;P.scrollTop=k?t:0;if(k&&g!=null&&P.querySelector('.gs'))P.querySelector('.gs').scrollLeft=g;
  if(VW.v==='ord'||VW.v==='cal')medCambia().then(c=>c&&VW.over&&!document.querySelector('dialog[open]')&&view()).catch(e=>console.warn('medición de las órdenes',e));}
async function go(v){if(S.mode!=='ver')setMode('ver');selOn=false;SEL.clear();VW.v=v;view();if(v==='plano'||v==='sub'){drawMarks();return;}await fresh();view();}
const otroPlano=async()=>{if(S.mod==='pln'&&!['plano','sub'].includes(VW.v))await go(VW.v);};
const verPlano=async()=>{if(VW.over)await go('plano');};
const zMenu=o=>actMenu(`Zonas de ${o.cod}: toca para marcar como terminada`,[...(C=>C.length>1?[{t:`✓ Terminar las ${C.length} que ya están completas`,fn:async()=>{const n=clone(R.get(o.id)),K=new Set(complZ(n).map(zk));for(const z of n.z)if(K.has(zk(z)))z.est='hec';autoEst(n);await saveOrd(n);drawMarks();nav();toast(`${K.size} zona(s) terminadas${n.est==='hec'?` · ${n.cod} terminada`:''}`);}}]:[])(complZ(o)),...o.z.map(z=>({t:`${z.est==='hec'?'✓':z.est==='eje'?'◐':z.est==='blo'?'✕':'○'} ${zNm(z)}`,fn:async()=>{const n=clone(R.get(o.id)),x=n.z.find(q=>zk(q)===zk(z)),fa=x.est==='hec'?null:falta(n,x);if(fa&&!confirm(`${faltaTx(n,x,fa)}.\n\n¿Darla por terminada igualmente?`))return;x.est=x.est==='hec'?'eje':'hec';autoEst(n);await saveOrd(n);drawMarks();nav();toast(`${zNm(z)}: ${ZE[x.est][0]}${n.est==='hec'?` · ${n.cod} terminada`:''}`);}}))]);
function layDlg(){const d=win('Qué se ve en el plano');d.body.innerHTML=`${lab('Color de las zonas',sel('col',[['cat','Por categoría de trabajo'],['est','Por estado'],['emp','Por empresa'],['tip','Por tipo de espacio']],lay.col))}${lab('Solo lo planificado el día',dat('day',lay.day))}${[['act','Actividades de cada zona'],['rec','Recursos asignados'],['rut','Rutas'],['av','Avance real pintado en Seguimiento']].map(([k,t])=>`<label class="pki"><input type="checkbox" data-c="${k}" ${lay[k]?'checked':''}><span>${t}</span></label>`).join('')}<div class="meta">${lay.col==='est'?Object.values(ZE).map(bad).join(' '):lay.col==='cat'?cfg().cats.map(c=>bad([c.n,c.c])).join(' '):lay.col==='emp'?empsOb().map(e=>bad([e.n,e.c])).join(' '):''}</div>`;d.foot.innerHTML='<button data-t0>Hoy</button><button data-t1>Todas las fechas</button><span style="flex:1"></span><button class="pri" data-a="x">Listo</button>';
  const ap=()=>{layS();nav();drawMarks();};d.addEventListener('change',e=>{const f=e.target.dataset.f,c=e.target.dataset.c;if(f)lay[f]=e.target.value;if(c)lay[c]=e.target.checked;ap();if(f==='col'){d.close();layDlg();}});d.addEventListener('click',e=>{if(e.target.matches('[data-t0]')){lay.day=today();ap();d.close();}if(e.target.matches('[data-t1]')){lay.day='';ap();d.close();}});d.showModal();}

/* ---------- Carga y refresco ---------- */
async function load(){R=new Map((await dbAll('pln')).map(r=>[r.id,r]));for(const r of R.values())PL.fix(r);mkDirty=true;}   // un dato raro no deja la vista en blanco
async function reload(){await load();await fijaObras();await fresh();if(S.mod==='pln')view();else nav();}
// reparte los m² ejecutados de un conducto entre los avances que lo pintan: en cada punto manda el último
function chapaDe(m){const LP=linePolys(m),E=ejecOf(m);if(!LP||!(E>0)||m.ud!=='m²'||!m.av?.length)return;const [w,h]=S.plan?.id===m.planId&&S.pw?[S.pw,S.ph]:[1.414,1],P=[];let t=0;
  LP.forEach((L,k)=>{const A=[0];for(let i=1;i<L.length;i++)A.push(A[i-1]+Math.hypot((L[i].x-L[i-1].x)*w,(L[i].y-L[i-1].y)*h));const T=A[A.length-1];if(!T)return;
    const B=[0,...A.map(a=>a/T)];   // cortes: vértices, bordes de las zonas y principio y fin de lo pintado
    for(let i=1;i<L.length;i++)for(const r of planOf(m.planId)?.regions||[])if(r.page===m.page)for(const Q of r.polys)Q.forEach((c,n)=>{const e=Q[(n+1)%Q.length],p=L[i-1],q=L[i],dx=q.x-p.x,dy=q.y-p.y,ex=e.x-c.x,ey=e.y-c.y,D=dx*ey-dy*ex;if(!D)return;const f=((c.x-p.x)*ey-(c.y-p.y)*ex)/D,g=((c.x-p.x)*dy-(c.y-p.y)*dx)/D;if(f>0&&f<1&&g>=0&&g<=1)B.push((A[i-1]+f*(A[i]-A[i-1]))/T);});
    for(const s of m.av)for(const [q,a,b] of s.iv||[])if(q===k)B.push(a,b);B.sort((a,b)=>a-b);let i=1;
    for(let j=1;j<B.length;j++){const d=B[j]-B[j-1];if(d<1e-9)continue;const u=(B[j]+B[j-1])/2;let g=null;for(const s of m.av)if(s.iv?.some(([q,a,b])=>q===k&&u>=a&&u<=b))g=s;if(g?.s!==2||!g.src)continue;
      while(i<L.length-1&&A[i]<u*T)i++;const f=(u*T-A[i-1])/(A[i]-A[i-1]||1),l=d*T;t+=l;P.push([g.src,l,L[i-1].x+(L[i].x-L[i-1].x)*f,L[i-1].y+(L[i].y-L[i-1].y)*f]);}});
  for(const [s,l,x,y] of P)(UM.get(s)||UM.set(s,[]).get(s)).push({p:m.planId,pg:m.page,x,y,z:m.zona||'',q:E*l/t});}
async function fresh(){if(!mkDirty)return;mkDirty=false;const A=await allMarks();MK=A.filter(m=>m.ot).map(({photos,...m})=>m);
  // cada unidad es del último avance que la dio por hecha
  UM=new Map();for(const m of A)if(m.mod==='med'&&m.av)chapaDe(m);
  UN=new Map();for(const m of A)if(m.mod==='med'&&m.cpts&&m.cav){const w=[];for(const x of m.cav)for(const i of x.u)w[i]=x.s===2?x.src:null;w.forEach((s,i)=>{if(s&&m.cpts[i])(UN.get(s)||UN.set(s,[]).get(s)).push({p:m.planId,pg:m.page,x:m.cpts[i].x,y:m.cpts[i].y,z:m.zona||''});});}}
// después de cada guardado de la app: memoria al día sin volver a leerlo todo
let nT=0;function changed(ops){let p=false,m=false;for(const o of ops){if(o.s==='pln'){p=true;o.v?R.set(o.v.id,clone(o.v)):R.delete(o.del);}if(o.s==='marks'&&(o.del||o.v.ot||o.v.cpts||o.v.av||MK.some(x=>x.id===o.v.id)))m=true;}if(ops.some(o=>o.s==='plans'))mkDirty=true;if(m)mkDirty=true;if(p||m){clearTimeout(nT);nT=setTimeout(async()=>{await fresh();nav();},60);}}

/* ---------- Pantalla: se añade a la de la app ---------- */
const css=document.createElement('style');css.textContent=`
body.mod-pln .dh,.pld .dh{background:#0f172a}
#plNav{display:none;flex-wrap:wrap;gap:5px;align-items:center;padding:5px 8px;background:#f4f5f7;border-bottom:1px solid #d5dae1;overflow-x:auto;scrollbar-width:none;flex:none}#plNav button{min-height:40px;padding:6px 11px;flex:none;font-size:14px;font-weight:600}#plNav button.on{background:var(--mc);border-color:var(--mc)}#plNav .sp{flex:1}#plNav .seg3{flex:none}#plNav .seg3 button{border:none;border-radius:0}#plNav.ot{background:#eef1f5;border-color:#d5dae1}#plNav .ell{flex:1;min-width:120px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-size:14px}
body.home #plSub,body.rep #plSub,body.home #plNav,body.rep #plNav,body.home #plv,body.home #plBar{display:none!important}
#plv{display:none;flex:1;overflow:auto;background:#f8fafc;padding:12px 16px 40px;-webkit-overflow-scrolling:touch}body.plv #plv{display:block}body.plv #viewer,body.plv #pgPill,body.plv #hint{display:none!important}
#plBar button.on{background:#cbd5e1}#plBar{display:none;position:fixed;bottom:14px;left:50%;transform:translateX(-50%);background:#0f172a;color:#fff;padding:8px 10px;border-radius:12px;gap:7px;align-items:center;z-index:6;box-shadow:0 4px 16px #0006;max-width:96vw;flex-wrap:wrap;justify-content:center}#plBar button{color:#0f172a;min-height:42px}#plBar button.pri{color:#0f172a;background:#fff;border-color:#fff;font-weight:700}
body.mod-pln #toast{bottom:84px}body.mod-pln #mExport{display:none!important}
#plSub{display:none;position:fixed;right:0;top:var(--barH,110px);bottom:0;width:350px;overflow:auto;background:#fff;border-left:1px solid #d5dae1;padding:10px 12px 30px;z-index:4;-webkit-overflow-scrolling:touch}body.plsub #plSub{display:block}body.plsub #viewer{margin-right:350px}body.plsub #plBar{left:calc(50% - 175px);max-width:calc(100vw - 370px)}body.plsub #pgPill{right:372px}body.pldim #stage canvas{opacity:.38}
#plSub h3{margin:8px 0;font-size:16px}#plSub h3:first-letter{text-transform:uppercase}#plSub .seg3{display:flex}#plSub .seg3 button{flex:1;min-height:40px}#plSub .seg3 button.on{background:#0f172a}#plSub .sbd{margin-top:8px}#plSub .sbd input{flex:1;min-width:0;border:1px solid #cbd5e1;border-radius:8px;padding:5px;min-height:40px}#plSub .sbb{display:flex;flex-wrap:wrap;gap:6px;margin:10px 0}#plSub .sbb button{min-height:40px;flex:1 1 45%}#plSub button.pri{background:#0f172a;border-color:#0f172a;color:#fff}#plSub .plk>div{flex:1;min-width:84px;padding:6px 8px}#plSub h4{margin:12px 0 2px;font-size:14px}#plSub .plt{font-size:13px}
.diz{align-items:center;border-bottom:1px solid #f1f5f9;padding:3px 0}.diz span{flex:1}.diz input{width:90px!important;flex:none}
@media (max-width:600px){#plNav{flex-wrap:nowrap}#plNav .sp{display:none}}
@media (max-width:900px){#plSub{top:auto;left:0;width:auto;height:44vh;border-left:none;border-top:2px solid #d5dae1}body.plsub #viewer{margin-right:0;margin-bottom:44vh}body.plsub #plBar{left:50%;bottom:calc(44vh + 12px);max-width:96vw}body.plsub #pgPill{right:22px;bottom:calc(44vh + 14px)}}
.plh{display:flex;gap:8px;align-items:center;flex-wrap:wrap;margin-bottom:10px}.plh h2{margin:0;font-size:20px;flex:1;min-width:150px}.plh button,.plh select,.plh input{min-height:40px;border-radius:8px;border:1px solid #cbd5e1;padding:6px 10px}.plh .seg3 button{border:none;border-radius:0}#plv button.pri,.pld .pri{background:#0f172a;border-color:#0f172a;color:#fff}#plv .seg3 button.on{background:#0f172a}
.plf{display:flex;gap:6px;flex-wrap:wrap;margin-bottom:10px}.plf select,.plf input{min-height:38px;border:1px solid #cbd5e1;border-radius:8px;padding:5px 8px;background:#fff;max-width:170px}.plE{text-align:center;color:#475569;padding:36px 12px}
.tw{overflow-x:auto;max-width:100%}.plt{border-collapse:collapse;width:100%;background:#fff;font-size:14px}.plt th{font-size:12px;color:#475569;text-align:left;white-space:nowrap}.plt td,.plt th{border-bottom:1px solid #e2e8f0;padding:6px 7px;vertical-align:top}.plt .n{text-align:right;white-space:nowrap}.plt small{color:#64748b}.plt.big td{padding:9px 8px}.pld .plt input,.pld .plt select{width:100%;min-width:74px;min-height:38px;padding:5px;border:1px solid #cbd5e1;border-radius:7px}.pld .plt input[type=date]{min-width:128px}.pld .plt select{min-width:112px}
.tap{cursor:pointer}.tap:active{background:#e6eaf0}.dt{display:inline-block;width:11px;height:11px;border-radius:3px;margin-right:6px}
.plo{display:flex;gap:10px;align-items:center;width:100%;text-align:left;margin:5px 0;padding:9px 11px;white-space:normal;background:#fff}.plo>i{width:8px;align-self:stretch;border-radius:4px;flex:none}.plo>span:not(.est){flex:1;min-width:0}.plo small{display:block;color:#64748b;font-size:12px;font-weight:400}
.pld{width:min(640px,97vw)}.pld[open]{display:flex;flex-direction:column;max-height:94vh;overflow:hidden}.pld .db{flex:1 1 auto;min-height:0;overflow:auto;max-height:none}.pld .dh,.pld .df{flex:none}.pld.plw{width:min(900px,98vw)}.pld h4,#plv h4{margin:8px 0 2px;font-size:14px}.pld button,.pld select{min-height:38px}.pld .three.e{grid-template-columns:1fr 1fr 1fr}.pld input[type=color],#plv input[type=color]{width:52px;height:38px;padding:2px;flex:none}
.pld fieldset{min-width:0}.omas{border-top:1px solid #e2e8f0;margin-top:4px;padding-top:4px}.omas>summary{cursor:pointer;min-height:44px;display:flex;align-items:center;gap:8px;padding:4px 2px}.omas>summary:before{content:'▸';font-size:18px}.omas[open]>summary:before{content:'▾'}.omas>*:not(summary){margin-bottom:8px}.plk{display:flex;gap:8px;flex-wrap:wrap}.plk>div{background:#f4f5f7;border:1px solid #d5dae1;border-radius:10px;padding:7px 12px;min-width:104px}.plk small{display:block;color:#5b6675;font-size:12px}.plk b{font-size:17px;white-space:nowrap}#report .plk{margin:8px 0}
.pk{max-height:52vh;overflow:auto}.pk h4{position:sticky;top:0;background:#fff;padding:6px 0;display:flex;justify-content:space-between;align-items:center}.pki{flex-direction:row!important;align-items:center;gap:10px!important;padding:8px 4px;font-size:15px;color:#111;border-bottom:1px solid #f1f5f9}.pki input{width:22px!important;height:22px;flex:none}.pki small{display:block;color:#64748b}
.rtp{display:flex;gap:8px;align-items:center;border:1px solid #e2e8f0;border-radius:10px;padding:7px;margin:5px 0;background:#fff}.rtp>div{flex:1;min-width:0}.rtp.mv{background:#e6eaf0;box-shadow:0 4px 14px #0003}.rth{font-size:24px;padding:10px 8px;touch-action:none;cursor:grab;color:#64748b}.rtb{display:flex;gap:3px}.rtp input,.rtp select{min-height:38px;border:1px solid #cbd5e1;border-radius:7px;padding:4px 7px;width:100%;min-width:0}.rtp .inrow input,.rtp .inrow select{flex:1 1 0;width:auto;min-width:112px}
.plw1{background:#fffbeb;border:1px solid #fcd34d;border-radius:10px;padding:8px 12px;margin-bottom:10px}.plw1 summary{font-weight:600;cursor:pointer;padding:4px 0}.plw1 div{padding:7px 2px;border-top:1px solid #fde68a;font-size:14px}
.gantt{display:flex;background:#fff;border:1px solid #cbd5e1;border-radius:8px;overflow:hidden}.gl{width:190px;flex:none;border-right:2px solid #cbd5e1}.gs{overflow-x:auto;flex:1;position:relative}.gh{height:30px;position:relative;border-bottom:1px solid #cbd5e1}.gn{height:38px;padding:9px 8px;font-size:13px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;border-bottom:1px solid #f1f5f9}.gn.g,.gg{background:#e2e8f0;font-weight:700}.gg{position:absolute;height:38px;font-size:0}
.gd{position:absolute;top:0;bottom:0;font-size:11px;padding:8px 2px;border-left:1px solid #e2e8f0;white-space:nowrap;color:#475569}.gd.nl{background:#f1f5f9}.gd.hoy{background:#d5dae1;font-weight:700}.gb{position:absolute;top:0;background:#f1f5f9}.gb.hoy{background:#e6eaf0}.ga{position:relative}.ga svg{position:absolute;left:0;top:0;pointer-events:none}
.gbar{position:absolute;height:22px;border-radius:6px;color:#fff;font-size:12px;font-weight:600;touch-action:none;cursor:grab;z-index:1;-webkit-user-select:none;user-select:none}.gbar.fix{cursor:pointer}.gbar span{position:absolute;left:7px;right:4px;top:3px;overflow:hidden;white-space:nowrap;text-overflow:ellipsis;pointer-events:none}.gbar .gr{position:absolute;right:-9px;top:-5px;width:22px;height:32px;cursor:ew-resize}.gbar .gr:after{content:'';position:absolute;left:7px;top:9px;width:4px;height:14px;background:#fff;border-radius:2px;box-shadow:0 0 0 1px #0004}.grl{position:absolute;height:5px;background:#16a34a;border-radius:3px;z-index:1}
.mes{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));gap:3px}.mes>b{text-align:center;font-size:12px;color:#475569}.mes>div{background:#fff;border:1px solid #e2e8f0;min-height:96px;padding:3px;border-radius:6px;overflow:hidden}.mes .out{opacity:.45}.mes .nl,.semv .nl{background:#f1f5f9}.mes .hoy,.semv .hoy{outline:2px solid #ea580c}.mes span{display:block;color:#fff;font-size:11px;border-radius:4px;padding:3px 4px;margin-top:2px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;cursor:pointer}.mes em{font-size:11px}
.semv{display:grid;grid-template-columns:repeat(7,minmax(150px,1fr));gap:5px;overflow-x:auto}.semv>div{background:#fff;border:1px solid #e2e8f0;border-radius:8px;padding:6px;min-height:200px}.semv h4{text-align:center}.semv .plo{flex-wrap:wrap;padding:7px;gap:4px 7px}.semv .plo>i{width:5px;align-self:auto;height:18px}.semv .plo>span:not(.est){flex:1 1 calc(100% - 20px);max-width:calc(100% - 13px);overflow-wrap:anywhere}
.plc{display:grid;grid-template-columns:repeat(auto-fit,minmax(310px,1fr));gap:12px}.plc fieldset{background:#fff}.wd{display:flex;gap:4px}.wd button{min-width:42px;min-height:42px}.wd button.on{background:#0f172a;border-color:#0f172a}.plc input{border:1px solid #cbd5e1;border-radius:7px;padding:6px;min-height:38px}
#plNav button{border-color:#d5dae1}.plk>div{border-radius:6px}.plo{border-color:#d5dae1}`;
document.head.appendChild(css);
const mkE=(t,id,b)=>{const e=document.createElement(t);e.id=id;b.parentNode.insertBefore(e,b);return e;};
mkE('div','plNav',$('#hint'));mkE('section','plv',$('#viewer'));mkE('div','plBar',$('#loupe'));mkE('aside','plSub',$('#loupe'));
// los avisos de la app salen bajo la última barra visible
{const ro=new ResizeObserver(()=>{const n=$('#plNav');document.documentElement.style.setProperty('--barH',Math.round((n.offsetHeight?n:$('#bar')).getBoundingClientRect().bottom)+'px');});['#bar','#tabs','#plNav'].forEach(q=>ro.observe($(q)));}
$('#dlgInf .db').insertAdjacentHTML('afterbegin','<button class="only-pln" data-pl="pdf">Informe de planificación y producción (PDF)</button><button class="only-pln" data-pl="csv">Órdenes por zona a Excel (CSV)</button><button class="only-pln" data-pl="csvh">Horas de cuadrillas a Excel (CSV)</button>');
$('#dlgInf').addEventListener('click',e=>{const k=e.target.closest('[data-pl]')?.dataset.pl;if(k==='pdf')repPln();else if(k)csv(k);});
$('#mZonas').insertAdjacentHTML('afterend','<button id="mOt" class="only-seg">Trabajar con una orden de planificación…</button><button id="mPt" class="only-seg">Partes de cuadrilla de hoy (horas y personal)</button>');
$('#mOt').onclick=()=>{$('#dlgMenu').close();const L=recs('ord').filter(o=>vivo(o)&&dates(o)&&(!S.plan||obraOf(o.planId)===obraOf(S.plan.id))).sort((a,b)=>(a.ini||'9')<(b.ini||'9')?-1:1);if(!L.length){toast('No hay órdenes con fechas en esta obra');return;}actMenu('Orden que se ejecuta',[...(act()?[{t:'✕ Salir de '+act().cod,fn:()=>setAct('')}]:[]),...L.map(o=>({t:`${o.cod} ${o.des||cat(o.cat).n} · ${fc(o.ini)} → ${fc(o.fin)}`,fn:()=>exec(R.get(o.id))}))]);};
$('#mPt').onclick=()=>{$('#dlgMenu').close();partes({d:today()});};
$('#mkOtGo').onclick=()=>{const o=R.get($('#mkOt').value);if(!o)return;if(S.edit?._new){toast('Guarda antes la marca');return;}closeDlg();ordDlg(o);};
$('#plBar').onclick=e=>{const b=e.target.closest('[data-t]');if(b)barDo(b.dataset.t);};
$('#plNav').onclick=async e=>{const b=e.target.closest('button');if(!b)return;const {tab,m,s}=b.dataset;if(tab){irTab(tab);return;}
  if(s){const o=act();if(!o)return;if(s==='off')setAct('');if(s==='par'){await fresh();partes({o:o.id});}if(s==='zon')zMenu(o);if(s==='ord')ordDlg(o);return;}
  if(!S.plan){toast('Abre primero un plano');return;}if(m==='lay'){layDlg();return;}
  if(m==='sel'){if(S.mode!=='ver')setMode('ver');selOn=!selOn;SEL.clear();nav();bar();drawMarks();if(selOn)toast('Toca las zonas que van juntas');return;}selOn=false;SEL.clear();if(/^pl-(rec|pol)$/.test(m)&&S.mode!==m&&zPrimera(m)){bar();nav();return;}if(m==='pl-edi'&&S.mode!==m)clearT();setMode(S.mode===m?'ver':m);};
$('#plSub').addEventListener('click',e=>{const b=e.target.closest('[data-sp],[data-sn],[data-sx],[data-sd],button[data-s1]');if(!b)return;const x=b.dataset;
  if(x.sp){SB.per=x.sp;SEL.clear();redrawAll();}if(x.sx)diaDlg(R.get(x.sx),redrawAll,true);if(x.sd){VW.d=x.sd;SB.per='d';redrawAll();}if(x.s1)subAct(x.s1);
  if(x.sn){const n=+x.sn;if(!n)VW.d=today();else if(SB.per==='m'){const d=D(VW.d.slice(0,8)+'01');d.setMonth(d.getMonth()+n);VW.d=iso(d);}else VW.d=addD(VW.d,SB.per==='s'?7*n:n);redrawAll();}});
$('#plSub').addEventListener('change',e=>{if('sday'in e.target.dataset&&e.target.value){VW.d=e.target.value;redrawAll();}if(e.target.dataset.s1==='dim')subAct('dim');});
const V=$('#plv');
V.addEventListener('change',async e=>{const t=e.target,x=t.dataset;if(x.pf){PF[x.pf]=t.value;view();}if('day'in x&&t.value){VW.d=t.value;view();}if('span'in x){VW.span=+t.value;localStorage.setItem('plSpan',t.value);view();}if('grp'in x){VW.grp=t.value;view();}
  const c=clone(cfg());if(x.cf){const v=parseNum(t.value);if(!(v>0&&v<=24)){alert('Pon una jornada entre 0 y 24 horas.');view();return;}await calEd(k=>{k.h=v;});}
  if(x.ct){const [i,k]=x.ct.split('.');if(!t.value.trim()){view();return;}c.cats[+i][k]=t.value.trim();await saveCfg(c);}if(x.ce){c.col[x.ce]=t.value;await saveCfg(c);}});
V.addEventListener('toggle',e=>{if(e.target.matches('.plw1'))VW.wOpen=e.target.open;},true);
V.addEventListener('click',async e=>{const b=e.target.closest('[data-mat],[data-ord],[data-rut],[data-emp],[data-uni],[data-v],[data-cal],[data-nav],[data-rec],[data-d],[data-dd],[data-wd],[data-fe],[data-cd]');if(!b||Date.now()-(G.end||0)<350)return;const x=b.dataset,c=clone(cfg());
  if(x.mat){const [a,k]=x.mat.split('|'),o=R.get(a);return matSave(o,o.mat.findIndex(q=>q.id===k));}
  if(x.ord)return ordDlg(R.get(x.ord));if(x.rut)return rutDlg(R.get(x.rut));if(x.emp)return empDlg(R.get(x.emp));if(x.d)return diaDlg(R.get(x.d),view);
  if(x.uni){const u=R.get(x.uni);return actMenu(u.n,[{t:'＋ Orden de trabajo con estas zonas',fn:()=>ordDlg(newOrd(u.z.filter(zReg)))},{t:'Cambiar zonas',fn:async()=>{const z=await pickZ(u.z,'Zonas de la unidad');if(z?.length){await put({...u,z:z.map(q=>({p:q.p,r:q.r}))});view();}}},{t:'Cambiar nombre',fn:async()=>{const n=await ask('Nombre de la unidad','',u.n);if(n?.trim()){await put({...u,n:n.trim()});view();}}},{t:'Eliminar unidad (las zonas y órdenes no se tocan)',dan:true,fn:async()=>{await dbBatch([{s:'pln',del:u.id}]);view();}}]);}
  if(x.cal){VW.cal=x.cal;localStorage.setItem('plCal',x.cal);return view();}if(x.rec){VW.rec=x.rec;return view();}if(x.dd){VW.d=x.dd;VW.cal='dia';return view();}
  if(x.nav){const n=+x.nav;if(!n)VW.d=today();else if(VW.v==='rec'||VW.cal==='dia')VW.d=addD(VW.d,n);else if(VW.cal==='mes'){const d=D(VW.d.slice(0,8)+'01');d.setMonth(d.getMonth()+n);VW.d=iso(d);}else VW.d=addD(VW.d,n*(VW.cal==='sem'||VW.span<=35?7:28));return view();}
  if(x.wd){const k=+x.wd,s=new Set(calC().dias);s.has(k)?s.delete(k):s.add(k);if(!s.size){toast('Tiene que quedar algún día laborable');return;}return calEd(q=>{q.dias=[...s];});}
  if(x.fe)return calEd(q=>{q.fest=q.fest.filter(f=>f!==x.fe);});
  if(x.cd){const q=c.cats[+x.cd],n=recs('ord').filter(o=>o.cat===q.id).length;if(n){alert(`«${q.n}» la usan ${n} orden(es). Cámbiales antes la categoría, o renómbrala.`);return;}if(c.cats.length<2)return;if(confirm(`¿Eliminar la categoría «${q.n}»?`)){c.cats.splice(+x.cd,1);return saveCfg(c);}return;}
  switch(x.v){case'nord':return ordDlg(newOrd());case'nrut':return rutDlg({...newRut(),pts:[]});case'drut':if(!S.plan){toast('Abre primero un plano');return;}await go('plano');setMode('pl-rut');return;case'pdf':return repPln();case'csv':case'csvh':return csv(x.v);
    case'repr':return reprogDlg();case'nmat':{const L=ords().filter(vivo);if(!L.length){toast('Crea primero la orden que necesita ese material');return;}return actMenu('¿Para qué orden?',L.map(o=>({t:`${o.cod} ${o.des||cat(o.cat).n}`,fn:()=>matSave(R.get(o.id),null)})));}
    case'nemp':{const n=await newEmp();view();if(n)empDlg(n);return;}case'ndia':return diaDlg(newDia({f:VW.d}),view);case'verdia':lay.day=VW.d;await go('plano');return;
    case'afe':{const f=$('#plFe').value;if(!f){toast('Elige la fecha');return;}return calEd(q=>{if(q.fest.includes(f))return false;q.fest.push(f);});}
    case'act':{const n=await ask('Nueva categoría','Nombre del tipo de trabajo','');if(n?.trim()){c.cats.push({id:uid(),n:n.trim(),cod:n.trim().slice(0,3).toUpperCase(),c:PCOLORS[c.cats.length%PCOLORS.length]});return saveCfg(c);}return;}
    case'traer':{const s=VW.d;if(!isWD(s)&&!confirm('Es un día no laborable. ¿Traer igualmente?'))return;const N=[];for(const o of recs('ord').filter(o=>enObra(o)&&vivo(o)&&o.est!=='blo'))for(const a of o.asg||[]){const i=a.ini||o.ini,f=a.fin||o.fin;if(!a.e||!i||s<i||s>f||!(a.n>0&&a.h>0))continue;
        // si esa empresa ya tiene parte ese día en la orden, aunque sea por zonas, no se repite
        if(recs('dia').some(q=>q.f===s&&q.o===o.id&&q.e===a.e))continue;if(!N.some(q=>q.o===o.id&&q.e===a.e))N.push(newDia({f:s,e:a.e,o:o.id,n:a.n,h:a.h}));}
      if(!N.length){toast('No hay nada nuevo previsto para ese día');return;}await put(...N);view();toast(`${N.length} cuadrilla(s) asignada(s)`);return;}}});
// Gantt: arrastrar la barra mueve fechas; el borde derecho cambia la duración
const G={};
V.addEventListener('pointerdown',e=>{const b=e.target.closest('.gbar');if(!b||b.classList.contains('fix')||e.button)return;const o=R.get(b.dataset.g);if(!o)return;e.preventDefault();G.b=b;G.o=o;G.x=e.clientX;G.r=!!e.target.closest('.gr');G.n=0;G.pw=+b.parentNode.dataset.pw;G.w=b.offsetWidth;G.l=b.offsetLeft;G.id=e.pointerId;try{b.setPointerCapture(e.pointerId);}catch{}});
V.addEventListener('pointermove',e=>{if(!G.b||e.pointerId!==G.id)return;G.n=Math.round((e.clientX-G.x)/G.pw);if(Math.abs(e.clientX-G.x)>6)G.mv=true;if(G.r)G.b.style.width=Math.max(G.pw,G.w+G.n*G.pw)+'px';else G.b.style.left=G.l+G.n*G.pw+'px';});
const gEnd=async e=>{if(!G.b||e.pointerId!==G.id)return;const {o,n,r,mv}=G;G.b=null;G.mv=false;if(!mv){if(e.type==='pointerup'){G.end=Date.now();ordDlg(o);}return;}G.end=Date.now();if(e.type==='pointercancel'||!n){view();return;}
  const C=calO(o),x=clone(o),dur=o.dur||wdays(o.ini,o.fin,C)||1;if(r){x.fin=addD(o.fin,n);if(x.fin<nextWD(x.ini,C))x.fin=nextWD(x.ini,C);x.dur=wdays(x.ini,x.fin,C)||1;x.fin=finOf(x.ini,x.dur,C);}else{x.ini=nextWD(addD(o.ini,n),C);x.dur=dur;x.fin=finOf(x.ini,dur,C);const k=diff(o.ini,x.ini);x.asg.forEach(q=>{if(q.ini)q.ini=addD(q.ini,k);if(q.fin)q.fin=addD(q.fin,k);});}
  await saveOrd(x);view();toast(`${x.cod}: ${fday(x.ini)} → ${fday(x.fin)} (${nf(x.dur)} días)`);};
V.addEventListener('pointerup',gEnd);V.addEventListener('pointercancel',gEnd);
new MutationObserver(()=>{if(S.mod==='pln'&&VW.home!==S.home){VW.home=S.home;view();}}).observe(document.body,{attributes:true,attributeFilter:['class']});

/* ---------- Lo que usa la app ---------- */
const HINT={'pl-mov':'Arrastra todas las zonas a la vez hasta que encajen con el plano','pl-rec':'Arrastra de esquina a esquina para delimitar una zona','pl-pol':'Toca las esquinas de la zona · arrastra una para moverla · toca la primera para cerrar','pl-edi':'Arrastra una esquina: se pega a la zona vecina · toca un lado para añadir otra · toca otra zona para ajustarla','pl-cut':'Arrastra una línea que cruce la zona de lado a lado','pl-rut':'Toca las paradas en orden, o dibuja el recorrido · dentro de una zona se crea parada'};
document.addEventListener('visibilitychange',()=>{if(!document.hidden&&S.mod==='pln'&&HOY!==today()&&!document.querySelector('dialog[open]'))view();});
// lo hecho que solo consta en partes: no pasa por Medición, así que no se certifica solo
/* ---------- Aislamiento a partir del tubo medido ----------
   Una marca por zona y partida de tubo: {ais:{partida del tubo, r: zona, q: lo último que calculó la app}}. La cantidad sale del tubo y lo ejecutado, de las órdenes de aislamiento */
const esAis=o=>/aisl/i.test(cat(o.cat).n),esTub=m=>m.mod==='med'&&!m.hl&&!m.ais&&!m.pieza&&m.kind!=='cond'&&m.ud==='ml'&&medUd(m)==='ml'&&(m.strokes?.length||m.pts?.length>1)&&m.partida&&m.cant!=null;
// lo ejecutado de una orden hasta el día f, por zona
function qHasta(o,f){const z=new Map(),ad=(k,q)=>z.set(k,(z.get(k)||0)+q);
  if(!porPlano(o)){for(const d of diasOf(o))if(d.q!=null&&d.f<=f)ad(zsOf(d).length===1?zk(zsOf(d)[0]):'',d.q);}
  else if(o.ud==='m²'){for(const m of MK)if(m.ot===o.id&&m.hl&&m.est==='res'&&(m.cierre||iso(new Date(m.created)))<=f)for(const u of UM.get(m.id)||[]){const z=zU(o.z,u.p,u.pg,u.x,u.y,u.z);ad(z?zk(z):'',u.q);}}
  else for(const m of MK)if(m.ot===o.id&&m.hl&&m.est==='res'&&m.medido!=null&&(m.cierre||iso(new Date(m.created)))<=f)for(const x of m.otq||[{r:'',q:m.medido}])ad(x.r?m.planId+'|'+x.r:'',x.q);
  return z;}
// reparte lo aislado entre las marcas de su zona según sus metros, sin pasar de lo que hay. q: marca → ejecutado · cub: orden → lo que ha entrado
async function aisEj(L,f='9999'){await fresh();const A=L.filter(m=>m.ais&&(m.ud!=='m²'||!aisJun(m.planId))),q=new Map(),cub=new Map(),v=new Map(A.map(m=>[m.id,0]));
  for(const o of recs('ord').filter(o=>['ml','m²'].includes(o.ud)&&o.est!=='can'&&esAis(o)).sort((a,b)=>cmpN(a.cod,b.cod))){
    const G0=A.filter(m=>m.ud===o.ud&&m.ais.r&&o.z.some(z=>z.p===m.planId&&z.r===m.ais.r));if(!G0.length)continue;const D=(o.qm?.des||'').split(' + ').filter(Boolean),E=G0.filter(m=>D.includes(m.partida)||D.includes(m.ais.partida)),G=E.length?E:G0,Z=qHasta(o,f);let t=0;
    const rep=(M,x)=>{const lib=M.map(m=>Math.max(0,m.cant-v.get(m.id))),C=sum(lib);if(!(C>0))return;const k=Math.min(1,x/C);M.forEach((m,i)=>v.set(m.id,v.get(m.id)+lib[i]*k));t+=C*k;};
    for(const [k,x] of Z)if(k)rep(G.filter(m=>m.planId+'|'+m.ais.r===k),x);if(Z.get(''))rep(G,Z.get(''));
    if(Z.size)G.forEach(m=>q.set(m.id,0));cub.set(o.id,q2(t));}
  for(const m of A)if(m.ejec!=null&&m.ejec!==m.ais.q)q.delete(m.id);else if(q.has(m.id))q.set(m.id,q2(v.get(m.id)));   // lo corregido a mano manda
  // la obra da el aislamiento por hecho con su chapa: la misma parte ejecutada de cada pieza
  const J=L.filter(m=>m.ais&&m.ud==='m²'&&aisJun(m.planId)&&!(m.ejec!=null&&m.ejec!==m.ais.q));
  if(J.length){const T=await allMarks(),D=new Map(T.filter(m=>m.mod==='seg'&&m.hl).map(m=>[m.id,m.cierre||iso(new Date(m.created))])),ids=new Set(J.map(m=>m.planId)),PZ=T.filter(m=>ids.has(m.planId)&&aisC(m));
    for(const a of J){const N=PZ.filter(m=>m.planId===a.planId&&aisCk(m)===a.ais.partida&&(m.zona||'')===(a.ais.zona||'')&&(m.uta||'')===(a.ais.uta||'')).map(m=>[m,f==='9999'?ejecOf(m):ejecAl(m,f,D).e]).filter(x=>x[1]!=null&&x[0].cant>0);if(N.length)q.set(a.id,q2(Math.min(a.cant,sum(N.map(([m,e])=>m.pieza.at*Math.min(1,e/m.cant))))));}}
  return {q,cub};}
// conducto con aislamiento: se agrupa por espesor y partida de chapa, y dentro por zona y UTA. La clave empieza por \u0002
const aisC=m=>m.mod==='med'&&!m.hl&&!m.ais&&m.pieza?.at>0&&m.cant!=null,aisCk=m=>'\u0002'+String(m.pieza.e)+'|'+(m.partida||''),esCk=k=>k?.[0]==='\u0002',aisNm=k=>esCk(k)?`${nf(+k.slice(1).split('|')[0])} mm · ${pD(k.slice(k.indexOf('|')+1))||'chapa sin partida'}`:pD(k),aisJun=pid=>!!fById(obraOf(pid))?.aisl?.jun;
function aisCond(p,M){const G=new Map();for(const m of M.filter(aisC)){const k=[aisCk(m),m.zona||'',m.uta||''].join('\u0001'),g=G.get(k)||G.set(k,{k:aisCk(m),z:m.zona||'',u:m.uta||'',q:0,L:[]}).get(k);g.q+=m.pieza.at;g.L.push(m);}
  return [...G.values()].map(g=>{const r=(p.regions||[]).find(r=>r.name===g.z&&g.L.some(m=>m.page===r.page)),pts=m=>(m.strokes?.length?m.strokes:[m.pts||[]]).flatMap(s=>s.flatMap((a,i)=>i?[{x:(a.x+s[i-1].x)/2,y:(a.y+s[i-1].y)/2},a]:[a])).concat({x:m.x,y:m.y});let q=null;
    for(const m of g.L){if(r&&m.page!==r.page)continue;q=pts(m).find(a=>!r||r.polys.some(P=>inPoly(P,a.x,a.y)));if(q){q={x:q.x,y:q.y,page:m.page};break;}}
    if(!q){const P=r?.polys[0],m=g.L[0];q=P?{x:sum(P.map(a=>a.x))/P.length,y:sum(P.map(a=>a.y))/P.length,page:r.page}:{x:m.x,y:m.y,page:m.page};}return {k:g.k,r:r?.id||'',zona:g.z,u:g.u,z:g.z,c:1,q:q2(g.q),...q};});}
// lo aislado que no está en ninguna partida: se avisa al certificar
const aisFalta=L=>{const Y=new Set(L.filter(m=>m.ais).map(m=>m.planId+m.ais.partida)),S1=L.filter(m=>aisC(m)&&!Y.has(m.planId+aisCk(m)));return {n:S1.length,q:q2(sum(S1.map(m=>m.pieza.at)))};};
// metros de cada partida de tubo por zona; lo que cae fuera de las zonas va aparte
async function aisCant(p,M){const T=new Map(),RG=p.regions||[];for(const m of M.filter(esTub)){const t=T.get(m.partida)||T.set(m.partida,{m:0,c:0,L:[]}).get(m.partida);t.m+=m.medido||0;t.c+=m.cant;t.L.push(m);}
  const Z=RG.length&&T.size?await medZonas({ud:'ml',z:RG.map(r=>({p:p.id,r:r.id}))}):new Map(),out=[];
  for(const [k,t] of T){let res=t.c;const f=t.m?t.c/t.m:1,pt=r=>{for(const m of t.L)if(!r||m.page===r.page)for(const s of m.strokes?.length?m.strokes:[m.pts])for(let i=0;i<s.length;i++){const a=s[i],b=s[i+1]||a;for(const u of [0,.25,.5,.75]){const x=a.x+(b.x-a.x)*u,y=a.y+(b.y-a.y)*u;if(r?r.polys.some(P=>inPoly(P,x,y)):!RG.some(g=>g.page===m.page&&g.polys.some(P=>inPoly(P,x,y))))return {x,y,page:m.page};}}return null;};
    for(const r of RG){const q=q2((Z.get(k)?.z.get(p.id+'|'+r.id)||0)*f);if(q<.005)continue;res-=q;const P=r.polys[0];out.push({k,r:r.id,zona:r.name,q,...(pt(r)||{x:sum(P.map(a=>a.x))/P.length,y:sum(P.map(a=>a.y))/P.length,page:r.page})});}
    if(res>.05)out.push({k,r:'',zona:'',q:q2(res),...(pt(null)||{x:t.L[0].x,y:t.L[0].y,page:t.L[0].page})});else if(res&&out.at(-1)?.k===k)out.at(-1).q=q2(out.at(-1).q+res);}
  return out;}
// crea, actualiza o quita las marcas de aislamiento de un plano. cf: partida de tubo → partida de aislamiento
async function aisOps(p,M,cf){const ya=M.filter(m=>m.ais),usa=new Set(),ops=[],av=[];let n=M.reduce((a,m)=>m.mod==='med'?Math.max(a,m.n||0):a,0);
  const C=[...await aisCant(p,M),...aisCond(p,M)].filter(c=>cf.has(c.k)),par=new Map(),ig=(m,c)=>!usa.has(m.id)&&m.ais.partida===c.k;
  // la misma de antes, aunque haya cambiado el nombre de su zona o su UTA: así no pierde lo certificado
  for(const f of [(m,c)=>m.ais.r===c.r&&(!c.c||(m.ais.zona||'')===c.z&&(m.ais.uta||'')===c.u),(m,c)=>c.c&&c.r&&m.ais.r===c.r&&(m.ais.uta||'')===c.u,(m,c)=>c.c&&m.ais.r===c.r&&(m.ais.zona||'')===c.z])for(const c of C)if(!par.has(c)){const o=ya.find(m=>ig(m,c)&&f(m,c));if(o){par.set(c,o);usa.add(o.id);}}
  for(const c of C){const o=par.get(c),pa=cf.get(c.k),U=c.c?'m²':'ml';
    const b=o||norm({id:uid(),planId:p.id,page:c.page,n:++n,created:Date.now(),mod:'med',cat:'med',kind:c.c?'cond':'tub',name:'Aislamiento · '+(c.c?aisNm(c.k):c.k.replace(/^\S+ · /,'')),x:c.x,y:c.y,photos:[],tol:.1,com:'Calculado por la app: '+(c.c?'el aislamiento de los conductos medidos, ':'los metros medidos de ')+'«'+(c.c?aisNm(c.k):c.k)+'»'+(c.r?'':' que caen fuera de las zonas')});
    const m={...b,partida:pa,cant:c.q,ud:U,zona:c.zona,...(c.c?{uta:c.u}:{}),ais:{...b.ais,partida:c.k,r:c.r,...(c.c?{zona:c.z,uta:c.u}:{})}};if(certSum(m)>c.q+.005)av.push(`${lbl(m)}: certificado ${fnum(certSum(m))} ${U} y ahora hay ${fnum(c.q)} ${U}`);if(!o||o.cant!==m.cant||o.partida!==m.partida||o.zona!==m.zona||(o.uta||'')!==(m.uta||'')||JSON.stringify(o.ais)!==JSON.stringify(m.ais))ops.push(m);}
  const del=ya.filter(m=>!usa.has(m.id)),qui=del.filter(m=>!certSum(m));for(const m of del)if(certSum(m))av.push(`${lbl(m)}: ya no hay ${m.ud==='m²'?'conducto aislado':'tubo'} medido, pero tiene ${fnum(certSum(m))} ${m.ud} certificados: se conserva`);
  return {ops,qui,av};}
const aisEst=(m,E)=>{if(m.ejec!=null&&m.ejec!==m.ais.q)return m;const q=E.q.get(m.id)??null;return m.ejec===q&&m.ais.q===q?m:{...m,ejec:q,ejSt:q==null?0:q>=m.cant-.005?2:q>0?1:0,ais:{...m.ais,q}};};
// pone al día las marcas ya creadas, si ha cambiado el tubo o lo aislado; no cuenta como paso para deshacer
let aisB=null;const aisSync=()=>aisB??=(async()=>{const all=(await marksLite()).some(m=>m.ais)?await allMarks():[],por=new Map();for(const m of all)if(m.ais)por.set(m.planId,1);let av=[];
  for(const id of por.keys()){const p=planOf(id);if(!p)continue;const M=all.filter(m=>m.planId===id),cf=new Map();for(const m of M)if(m.ais&&!cf.has(m.ais.partida))cf.set(m.ais.partida,m.partida);
    const pm=new Map(M.filter(m=>m.ais).map(m=>[m.id,m.partida])),r=await aisOps(p,M,cf);for(const m of r.ops)if(pm.has(m.id))m.partida=pm.get(m.id);av.push(...r.av);
    const N=new Map(M.filter(m=>m.ais&&!r.qui.includes(m)).map(m=>[m.id,m]));for(const m of r.ops)N.set(m.id,m);const E=await aisEj([...N.values()]),ops=[];for(const m of N.values()){const x=aisEst(m,E),o=M.find(y=>y.id===m.id);if(!o||JSON.stringify({...x,photos:0})!==JSON.stringify({...o,photos:0}))ops.push({s:'marks',v:{...x,updated:Date.now()}});}
    for(const m of r.qui)ops.push({s:'marks',del:m.id});
    if(ops.length){const u=US.busy;US.busy=true;try{await dbBatch(ops);}finally{US.busy=u;}if(S.plan?.id===id){S.marks=await dbByPlan(id);updInfo();renderList();drawMarks();}}}
  if(av.length)toast('Aislamiento: '+av.slice(0,2).join(' · '));})().finally(()=>{aisB=null;});
async function aisDlg(){if(!S.plan){toast('Abre primero un plano');return;}const p=S.plan,M=await dbByPlan(p.id),T=new Map();for(const m of M.filter(esTub))T.set(m.partida,q2((T.get(m.partida)||0)+m.cant));
  for(const m of M.filter(aisC))T.set(aisCk(m),q2((T.get(aisCk(m))||0)+m.pieza.at));
  if(!T.size){alert('En este plano no hay nada que aislar: ni tubería medida en ml y con partida, ni conducto con su espesor de aislamiento puesto en la ficha.');return;}
  const sinP=M.filter(m=>m.mod==='med'&&!m.hl&&m.kind==='tub'&&!m.partida&&m.cant!=null&&m.ud==='ml'),AC=obraCtr().filter(o=>o.ud==='m²'&&/aisl|coquilla|elastom|EI ?-?\d{2,3}/i.test(o.n)&&!/tuber/i.test(o.n)&&!M.some(m=>m.pieza&&m.partida===o.n)).sort((a,b)=>cmpN(a.n,b.n)),C=obraCtr().filter(o=>o.ud==='ml'&&!T.has(o.n)),es=o=>/aisl|coquilla|elastom/i.test(o.n)&&!/conducto/i.test(o.n),A=C.filter(es).sort((a,b)=>cmpN(a.n,b.n)),cf=new Map(M.filter(m=>m.ais).map(m=>[m.ais.partida,m.partida])),K=[...T.keys()].sort((a,b)=>esCk(a)-esCk(b)||cmpN(a,b));
  // propuesta: la única partida de aislamiento con el mismo diámetro o espesor
  const dn=t=>/(?:Ø|DN ?|D)(\d{2,3})\b/i.exec(t)?.[1],prop=k=>{if(esCk(k)){const e=k.slice(1).split('|')[0],L=AC.filter(o=>new RegExp('(^|\\D)'+e+' ?mm','i').test(o.n));return L.length===1?L[0].n:null;}const d=dn(k),L=d?A.filter(o=>dn(o.n)===d):[];return L.length===1?L[0].n:null;};
  const d=win('Aislamiento de tubería y de conducto','plw'),hT=K.some(k=>!esCk(k)),hC=K.some(esCk),cr=fById(obraOf(p.id))?.aisl||{},ops=(v,k)=>`<option value="\u0002">No calcular</option><option value="" ${v===''?'selected':''}>Calcular, sin partida todavía</option>${[...new Set([...(v?[v]:[]),...(esCk(k)?AC:A).map(o=>o.n)])].map(n=>`<option value="${esc(n)}" ${n===v?'selected':''}>${esc(pD(n))}</option>`).join('')}<option value="\u0001">Otra partida…</option>`;
  d.body.innerHTML=`${hT?'<p class="meta"><b>Tubería:</b> los mismos metros que el tubo, repartidos por zonas. Lo ejecutado sale de las órdenes en ml de la categoría «Aislamiento».</p>':''}${hC?`<p class="meta"><b>Conducto:</b> ${cr.eq?'los mismos m² que la chapa':'los m² calculados con la medida exterior'}, por zona y UTA. Lo ejecutado ${cr.jun?'va con la chapa: al darla por hecha, su aislamiento también':'sale de las órdenes en m² de la categoría «Aislamiento»'}. Se cambia en Datos de la obra.</p>`:''}${A.length||!hT?'':'<p class="venc">En el contrato de esta obra no hay ninguna partida de aislamiento de tubería en ml. Puedes calcularlo sin partida: saldrá como «Sin asignar» y no se certificará hasta que la pongas.</p>'}
    <table class="plt"><tr><th>Medido</th><th class="n">Cantidad</th><th>Partida de su aislamiento</th></tr>${K.map((k,i)=>{const v=cf.has(k)?cf.get(k):prop(k),pr=!cf.has(k)&&v;return `<tr><td>${esc(aisNm(k))}</td><td class="n">${fnum(T.get(k))} ${esCk(k)?'m²':'ml'}</td><td><select data-i="${i}">${ops(v,k)}</select>${pr?`<small>propuesta por el ${esCk(k)?'espesor':'diámetro'}: compruébala</small>`:''}</td></tr>`;}).join('')}</table>
    ${sinP.length?`<p class="venc">${sinP.length} tramo(s) de tubo sin partida (${fnum(q2(sum(sinP.map(m=>m.cant))))} ml) no entran: ponles antes la suya.</p>`:''}${(p.regions||[]).length||!hT&&cr.jun?'':'<p class="venc">Este plano no tiene zonas. Sin ellas no se puede saber qué aislamiento está hecho: dibújalas en Planificación.</p>'}`;
  d.foot.innerHTML='<span style="flex:1"></span><button data-a="x">Cancelar</button><button class="pri" data-b="ok">Calcular</button>';
  d.addEventListener('change',async e=>{const s=e.target.closest('[data-i]');if(!s||s.value!=='\u0001')return;const t=(await ask('Partida del aislamiento','Escribe su nombre o su código del contrato','')||'').trim();if(!t){s.value='\u0002';return;}s.insertAdjacentHTML('afterbegin',`<option value="${esc(pK(t,'',true))}">${esc(t)}</option>`);s.value=pK(t,'',true);});
  d.addEventListener('click',async e=>{const b=e.target.closest('[data-b=ok]');if(!b||b.disabled)return;const N=new Map();d.querySelectorAll('[data-i]').forEach(s=>{if(s.value!=='\u0002'&&s.value!=='\u0001')N.set(K[+s.dataset.i],s.value);});
    if(!N.size&&!cf.size){toast('Elige al menos una partida');return;}const dup=[...new Set(M.filter(m=>m.mod==='med'&&!m.ais&&!m.hl&&m.partida&&[...N.values()].includes(m.partida)).map(m=>m.partida))];
    if(dup.length&&!confirm(`Ya hay mediciones hechas a mano con: ${dup.map(pD).join(', ')}.\n\nSi es el mismo aislamiento, se contaría dos veces. ¿Calcularlo igualmente?`))return;b.disabled=true;
    try{const r=await aisOps(p,M,N);if(r.qui.length&&!confirm(`Se quitan ${r.qui.length} marca(s) de aislamiento calculadas antes. ¿Seguir?`))return;const X=new Map(M.filter(m=>m.ais&&!r.qui.includes(m)).map(m=>[m.id,m]));for(const m of r.ops)X.set(m.id,m);const E=await aisEj([...X.values()]);
      US.g++;await dbBatch([...[...X.values()].map(m=>({s:'marks',v:{...aisEst(m,E),updated:Date.now()}})),...r.qui.map(m=>({s:'marks',del:m.id}))]);S.marks=await dbByPlan(p.id);updInfo();renderList();updMeas();drawMarks();d.close();
      const L=[...X.values()],tt=u=>{const Q=L.filter(m=>m.ud===u);return Q.length?`${fnum(q2(sum(Q.map(m=>m.cant))))} ${u} (hecho ${fnum(q2(sum(Q.map(m=>E.q.get(m.id)||0))))})`:'';};toast(`Aislamiento: ${[tt('ml'),tt('m²')].filter(Boolean).join(' y ')} en ${L.length} marca(s)`+(r.av.length?` · ${r.av[0]}`:''));}finally{b.disabled=false;}});
  d.showModal();}
/* ---------- Comisionado: sistemas › tipos de equipo › equipamiento. Se guarda en la obra (folder.cxe) y vale para todos sus planos.
   eq.v[sistema][atributo]=[nominal,diseño]; sistema '' = del equipo entero. La ficha del plano se une por el rótulo ---------- */
const EQS=['Agua enfriada','Agua caliente','Agua caliente sanitaria','Agua fría','Agua de condensación de torres','Agua de calderas'];
const eqK=r=>String(r||'').trim().replace(/\s+/g,' ').toUpperCase(),eqZ=r=>fold(r).replace(/[^a-z0-9]/g,'').replace(/(^|[a-z])0+(?=\d)/g,'$1'),uK=u=>fold(u||'').replace(/³/g,'3').replace(/²/g,'2').replace(/\s/g,'');
const eqN=v=>v==null||v===''?'':typeof v==='number'?fnum(v,Math.min(6,(String(v).split('.')[1]||'').length)):String(v);
const eqCat=n=>/^(grupos? de (bomb|pres)|electrobomb|circulador)/i.test(fold(n))?'bom':cxGuess(n),eqGl=n=>/electric|consumo|motor|peso|ventilador|aire|impulsion|retorno|sonor|estatica|maxim|minim/.test(fold(n));
/* Atributos de partida de cada clase de equipo; cada obra quita o añade los suyos. g: uno por equipo · nm: solo dato, no se mide */
const EQBN={uta:'Climatizador',enf:'Enfriadora',ext:'Extractor',ind:'Inductor',exp:'Expansión',ccf:'Regulador de caudal',rej:'Rejilla',icp:'Intercambiador',sil:'Silenciador',crg:'Compuerta'};
const EQB=(p=>({fcu:[p,['Caudal de agua','l/h'],['Caudal de aire','m³/h'],['Presión estática disponible','Pa']],uta:[p,['Caudal de agua','l/h'],['Caudal de impulsión','m³/h'],['Caudal de retorno','m³/h'],['Presión estática disponible','Pa']],bom:[['Caudal','m³/h'],['Altura manométrica','m.c.a.'],['Potencia eléctrica','kW']],enf:[p,['Caudal de agua','m³/h'],['Potencia eléctrica','kW']],
  cal:[p,['Caudal de agua','m³/h']],tor:[p,['Caudal de agua','m³/h']],ext:[['Caudal de aire','m³/h'],['Presión estática disponible','Pa'],['Potencia eléctrica','kW']],ind:[p,['Caudal de agua','l/h'],['Caudal de aire primario','m³/h']],ccf:[['Caudal máximo','m³/h'],['Caudal mínimo','m³/h']],rej:[['Caudal de aire','m³/h']],icp:[p,['Caudal del primario','m³/h'],['Caudal del secundario','m³/h'],['Pérdida de carga del primario','kPa'],['Pérdida de carga del secundario','kPa']],sil:[['Pérdida de carga','Pa']]}))(['Potencia térmica','kW']);
const eqNm=n=>/^potencia (termica|frigorifica|calorifica|de frio|de calor|en frio|en calor)/.test(fold(n)),eqAt=(n,u)=>({n,u,...(eqGl(n)?{g:1}:{}),...(eqNm(n)?{nm:1}:{})}),eqBas=k=>(EQB[k]||[]).map(([n,u])=>eqAt(n,u));
const eqD=ob=>{const c=fById(ob)?.cxe;return {sis:[...(c?.sis||EQS)],tip:clone(c?.tip||[]),eq:clone(c?.eq||[])};};
const eqOf=(D,nm)=>{const k=eqK(nm);return k?D.eq.find(e=>eqK(e.r)===k):null;},eqT=(D,e)=>D.tip.find(t=>t.id===e?.t),eqSs=(D,e)=>Object.keys(e.v).filter(Boolean).sort((a,b)=>D.sis.indexOf(a)-D.sis.indexOf(b));
const eqTx=(D,e)=>{const t=eqT(D,e);return [t?.n,[t?.marca,t?.serie].filter(Boolean).join(' '),e.mod&&'modelo '+e.mod].filter(Boolean).join(' · ');};
// lo que es del equipo entero va en '' y lo demás en su sistema
function eqNorm(D,e){const A=eqT(D,e)?.at||[],S1=eqSs(D,e);if(!S1.length)return e;const g=e.v['']??={};for(const a of A)if(a.g){for(const s of S1)if(e.v[s][a.n]){g[a.n]??=e.v[s][a.n];delete e.v[s][a.n];}}else if(g[a.n]){e.v[S1[0]][a.n]??=g[a.n];delete g[a.n];}if(!Object.keys(g).length)delete e.v[''];return e;}
const eqRows=(D,e)=>['',...eqSs(D,e)].flatMap(s=>(eqT(D,e)?.at||[]).filter(a=>!a.nm&&e.v[s]?.[a.n]?.[1]>0).map(a=>({n:a.n,u:a.u||'',...(s?{s}:{}),d:e.v[s][a.n][1],l:1})));
// pone en una ficha del plano lo que dice la lista: protocolo, sistemas y diseño. No toca lo medido ni un diseño escrito a mano
function eqAp(m,D=eqD(obraOf(m.planId)),quita){const e=eqOf(D,m.name);if(!e&&!quita)return m;const y=clone({...m,photos:[]});y.photos=m.photos;let ch=false;const t=e&&eqT(D,e),ss=e?eqSs(D,e):[],sT=ss.join(' + '),W=e?eqRows(D,e):[],hay=Object.values(y.cx||{}).some(p=>Object.keys(p?.i||{}).length);
  if(t?.cat&&CXT[t.cat]&&y.eqc!==t.cat){if(y.cat===t.cat||!hay){if(y.cat!==t.cat&&!(y.cx?.pru?.q||[]).some(q=>q.d!=null||q.m!=null||q.x||q.na)&&y.cx?.pru)delete y.cx.pru.q;y.cat=t.cat;y.eqc=t.cat;ch=true;}}
  if((ss.length||quita&&y.eqs)&&(!y.sis||y.sis===y.eqs)&&(y.sis||'')!==sT){y.sis=sT;y.eqs=sT;ch=true;}
  const q0=JSON.stringify(cxQ(y)),v=k=>k==null||k==='';let Q=JSON.parse(q0);
  for(const w of W){const nm=q=>fold(q.n)===fold(w.n),x=Q.find(q=>q.l&&nm(q)&&(q.s||'')===(w.s||''))||Q.find(q=>!q.l&&nm(q)&&uK(q.u)===uK(w.u)&&((q.s||'')===(w.s||'')||!q.s&&ss.length<2));
    if(!x)Q.push({...w});else if(x.l||v(x.d)||x.d===w.d){x.d=w.d;x.u=w.u;x.l=1;if(w.s)x.s=w.s;delete x.x;}}
  const en=q=>W.some(w=>fold(w.n)===fold(q.n)&&(w.s||'')===(q.s||''));
  Q=Q.filter(q=>!q.l||en(q)||!v(q.m));for(const q of Q)if(q.l&&!en(q)){delete q.l;q.x=1;}
  // las medidas del protocolo que la lista ya trae con su diseño no se piden dos veces
  Q=Q.filter(q=>q.l||q.x||q.na||!v(q.d)||!v(q.m)||!W.some(w=>fold(w.n)===fold(q.n)||[w.n,q.n].every(n=>/^caudal de agua/.test(fold(n)))||/^caudal (maximo|minimo)$/.test(fold(q.n))&&/^caudal( de aire| nominal| constante)?$/.test(fold(w.n))&&uK(q.u)===uK(w.u)));
  if(JSON.stringify(Q)!==q0){y.cx??={};y.cx.pru??={};y.cx.pru.q=Q;if(cxPhSt(y,'pru')!=='ok')delete y.cx.pru.d;ch=true;}
  return ch?y:m;}
const eqMs=async ob=>(await allMarks()).filter(m=>m.mod==='cx'&&obraOf(m.planId)===ob);
const eqEf=(D,M)=>M.map(m=>[m,eqAp(m,D)]).filter(([a,b])=>a!==b);
async function eqPut(ob,D){const f=fById(ob);D.eq.forEach(e=>eqNorm(D,e));D.eq.sort((a,b)=>cmpN(a.r,b.r));D.tip.sort((a,b)=>cmpN(a.n,b.n));const N=eqEf(D,await eqMs(ob)).map(x=>x[1]),t=Date.now(),F={...f,cxe:D,ts:t};
  await fPut([['folders',F],...N.map(m=>['marks',{...m,updated:t,ts:t}])]);Object.assign(f,F);for(const id of new Set(N.map(m=>m.planId))){touchData(id);if(US.pid===id){US.st=[];US.re=[];updUndo();}US.by.delete(id);}
  if(N.length&&S.plan){S.marks=await dbByPlan(S.plan.id);updInfo();renderList();drawMarks();}return N.length;}
// una obra que pasa a estar dentro de otra lleva su lista; lo que ya existe en la de destino manda
function eqMerge(a,b){if(!b?.cxe)return {};const D={sis:[...(a.cxe?.sis||EQS)],tip:clone(a.cxe?.tip||[]),eq:clone(a.cxe?.eq||[])},I={};for(const s of b.cxe.sis||[])if(!D.sis.some(x=>fold(x)===fold(s)))D.sis.push(s);
  for(const t of b.cxe.tip||[]){const o=D.tip.find(x=>fold(x.n)===fold(t.n));if(o){I[t.id]=o.id;for(const x of t.at)if(!o.at.some(y=>y.n===x.n))o.at.push(x);}else D.tip.push(clone(t));}
  for(const e of b.cxe.eq||[])if(!eqOf(D,e.r))D.eq.push({...clone(e),t:I[e.t]||e.t});return {cxe:D};}
// una copia manipulada no debe traer datos con otra forma
function eqSan(c){const tx=(v,n=80)=>String(v??'').slice(0,n),ar=v=>Array.isArray(v)?v.filter(x=>x&&typeof x==='object'):[],ob=v=>v&&typeof v==='object'&&!Array.isArray(v)?v:{},va=v=>v==null||v===''?null:typeof v==='number'?(isFinite(v)?v:null):tx(v);c=ob(c);
  const tip=ar(c.tip).filter(t=>/^[\w.:-]{1,80}$/.test(t.id)&&t.n).map(t=>({id:t.id,n:tx(t.n),marca:tx(t.marca),serie:tx(t.serie),obs:tx(t.obs,300),cat:Object.hasOwn(CXT,t.cat)?t.cat:'otr',at:ar(t.at).filter(a=>a.n).map(a=>({n:tx(a.n),u:tx(a.u,20),...(a.g?{g:1}:{}),...(a.nm?{nm:1}:{})}))})),K=new Set();
  return {sis:Array.isArray(c.sis)?[...new Set(c.sis.filter(s=>typeof s==='string'&&s.trim()).map(s=>s.slice(0,80)))]:[...EQS],tip,eq:ar(c.eq).filter(e=>e.r&&!K.has(eqK(e.r))&&K.add(eqK(e.r))).map(e=>({r:tx(e.r),t:tx(e.t),mod:tx(e.mod),v:Object.fromEntries(Object.entries(ob(e.v)).map(([s,o])=>[s.slice(0,80),Object.fromEntries(Object.entries(ob(o)).filter(x=>Array.isArray(x[1])).map(([n,x])=>[n.slice(0,80),[va(x[0]),va(x[1])]]))]))}))};}
/* Excel: una fila por equipo y sistema. Los atributos son las columnas «… nominal (ud)» y «… diseño (ud)» */
const EQC={r:/^(equipos?|equipamiento|rotulo|etiqueta|tag|codigo( de equipo)?)$/,t:/^(tipo|tipos? de equipos?)$/,ma:/^(marca|fabricante)$/,se:/^(serie|gama)$/,mo:/^modelo$/,si:/^(sistemas?|circuito)$/};
// huella de un equipo, sin depender del orden en que se escribieron sus datos
const eqSig=e=>JSON.stringify([e.r,e.t,e.mod||'',Object.keys(e.v).sort().map(s=>[s,Object.keys(e.v[s]).filter(n=>e.v[s][n].some(x=>x!=null)).sort().map(n=>[n,e.v[s][n]])])]);
const eqHn=n=>String(n||'').replace(/[[\]:*?\/\\']/g,' ').replace(/\s+/g,' ').trim().slice(0,31).trim();
// cada hoja es de un tipo: por su nombre, o por la columna «Tipo de equipo» si la lleva
function eqXls(H,D){const o={D,hoja:'',nue:[],cam:[],ig:0,malos:[],av:[],ign:[],sisN:[],tipN:[],txt:0,sin:0,vac:0},G=new Map(),av=t=>{if(!o.av.includes(t))o.av.push(t);},HA=new Map(),hs=[];
  for(const h of H){let hd=-1,C;const R=h.R;for(let i=0;i<Math.min(30,R.length)&&hd<0;i++){C={};R[i].forEach((c,j)=>{const t=fold(c).trim();for(const k in EQC)if(C[k]==null&&EQC[k].test(t)){C[k]=j;break;}});if(C.r!=null&&(C.t!=null||C.mo!=null||C.si!=null))hd=i;}
    if(hd<0)continue;hs.push(h.n);const A=[],hk=fold(eqHn(h.n)),th=D.tip.find(t=>fold(eqHn(t.n))===hk)?.n||(C.t==null&&Object.keys(EQB).map(k=>EQBN[k]||CXT[k].n).find(n=>fold(eqHn(n))===hk))||'';
    R[hd].forEach((c,j)=>{if(!c||Object.values(C).includes(j))return;const f=fold(c),no=/\bnominal/.test(f),di=/\b(diseno|proyecto)\b/.test(f),u=/[([]([^()[\]]*)[)\]]\s*$/.exec(c),n=c.replace(/[([][^()[\]]*[)\]]\s*$/,'').replace(/(^|\s)((de|en) )?(nominal(es)?|dise[ñn]o|proyecto)(?=\s|$)/gi,' ').replace(/\s+/g,' ').replace(/^[\s\-·:,]+|[\s\-·:,]+$/g,'');if(no===di||!n){if(!o.ign.includes(c))o.ign.push(c);return;}A.push({j,k:di?1:0,n:n[0].toUpperCase()+n.slice(1),u:(u?.[1]||'').trim()});});
    if(th)HA.set(fold(th),A);
    R.slice(hd+1).forEach((l,x)=>{const g=k=>C[k]==null?'':String(l[C[k]]??'').trim().replace(/\s+/g,' '),r=g('r');if(!r){if(l.some(Boolean))o.sin++;return;}if(/^ejemplo/i.test(r))return;const k=eqK(r),tc=g('t'),y={f:`${h.n}, fila ${hd+2+x}`,r,t:tc||th,ma:g('ma'),se:g('se'),mo:g('mo'),s:g('si'),v:A.map(a=>{const c=l[a.j];if(c==null||c==='')return null;const n=h.N?.has((hd+1+x)+','+a.j)?+c:parseNum(c);if(Number.isNaN(n)){o.txt++;return {...a,v:String(c)};}return {...a,v:n};}).filter(Boolean)};
      // rótulo del plano que se ha dejado sin rellenar: no es un error ni un equipo
      if(!tc&&!y.mo&&!y.s&&!y.v.length&&!eqOf(D,r)){o.vac++;return;}if(!G.has(k))G.set(k,[]);G.get(k).push(y);});}
  if(!hs.length)return {err:'No encuentro la fila de títulos en ninguna hoja. Hace falta una columna «Equipo» y otra «Tipo de equipo», «Modelo» o «Sistema». Descarga la plantilla de la app para ver la forma.'};
  o.hoja=hs.join(', ');
  for(const L of G.values()){const r=L[0].r,mal=t=>o.malos.push([r,L.map(x=>x.f).join(' · '),t]),dif=(k,f)=>new Set(L.map(x=>x[k]).filter(Boolean).map(f)).size>1,uno=k=>L.map(x=>x[k]).find(Boolean)||'',e0=eqOf(D,r);
    if(dif('t',fold)){mal('tiene dos tipos de equipo distintos');continue;}if(dif('mo',eqK)){mal('tiene dos modelos distintos');continue;}if(L.some(x=>/[;+]/.test(x.s))){mal('lleva varios sistemas en una celda: pon una fila por sistema');continue;}
    const cs=L.filter(x=>x.s).length,S0=e0?eqSs(D,e0):[];if(cs&&cs<L.length){mal('le falta el sistema en alguna fila');continue;}if(!cs&&S0.length>1&&L.some(x=>x.v.length)){mal(`está en ${S0.length} sistemas y la fila no dice cuál`);continue;}
    const tn=uno('t'),t0=tn?D.tip.find(t=>fold(t.n)===fold(tn)):eqT(D,e0);if(!t0&&!tn){mal('no dice el tipo de equipo');continue;}
    const V={},atr=n=>t0?.at.find(a=>fold(a.n)===fold(n)),can=s=>D.sis.find(x=>fold(x)===fold(s))||o.sisN.find(x=>fold(x)===fold(s))||s;let c='';
    for(const x of L){const s=x.s?can(x.s):S0[0]||'';if(s)V[s]??={};for(const a of x.v){const b=atr(a.n);if(b&&a.u&&uK(b.u)!==uK(a.u)){av(`${a.n}: en «${t0.n}» va en ${b.u||'(sin unidad)'} y el Excel lo trae en ${a.u}. No se carga`);continue;}
        const k=(b?b.g:eqGl(a.n))?'':s,q=(V[k]??={})[b?.n||a.n]??=[null,null];if(q[a.k]!=null&&q[a.k]!==a.v)c=`tiene dos valores distintos de ${a.n.toLowerCase()}`;q[a.k]=a.v;}}
    if(c){mal(c);continue;}
    let t=t0;if(!t){t={id:uid(),n:tn,marca:uno('ma'),serie:uno('se'),obs:'',cat:Object.keys(EQB).find(k=>fold(EQBN[k]||CXT[k].n)===fold(tn))||eqCat(tn),at:[]};for(const a of HA.get(fold(tn))||[])if(!t.at.some(b=>fold(b.n)===fold(a.n)))t.at.push(eqAt(a.n,a.u));D.tip.push(t);o.tipN.push(tn);}
    for(const [k,q] of [['marca',uno('ma')],['serie',uno('se')]])if(q&&!t[k])t[k]=q;else if(q&&fold(q)!==fold(t[k]))av(`${t.n}: ${k} «${t[k]}» en la app y «${q}» en el Excel (${r}). Se conserva la de la app: si son equipos distintos, crea otro tipo`);
    for(const x of L)for(const a of x.v)if(!t.at.some(b=>fold(b.n)===fold(a.n)))t.at.push(eqAt(a.n,a.u));
    for(const s of Object.keys(V))if(s&&!D.sis.includes(s)){D.sis.push(s);o.sisN.push(s);}
    const e=e0?clone(e0):{r,t:t.id,mod:'',v:{}},v0=e.v,j0=e0&&eqSig(eqNorm(D,clone(e0)));e.t=t.id;if(uno('mo'))e.mod=uno('mo');
    e.v={};for(const s of ['',...(cs?D.sis.filter(s=>V[s]):S0)]){const x=clone(v0[s]||{});for(const [n,q] of Object.entries(V[s]||{}))x[n]=[q[0]??x[n]?.[0]??null,q[1]??x[n]?.[1]??null];if(s||Object.keys(x).length)e.v[s]=x;}
    eqNorm(D,e);if(!e0){D.eq.push(e);o.nue.push(e);}else if(eqSig(e)!==j0){D.eq[D.eq.indexOf(e0)]=e;o.cam.push(e);}else o.ig++;}
  return o;}
const eqLet=i=>{let s='';for(i++;i;i=Math.floor((i-1)/26))s=String.fromCharCode(65+(i-1)%26)+s;return s;};
/* Plantilla y copia a la vez: una hoja por tipo, con los atributos de ese tipo, lo que ya hay y los rótulos del plano sin dar de alta */
const EQAY='Cómo rellenarlo';
function eqHojas(D,M=[]){const T=D.tip.length?D.tip:['fcu','uta','bom','enf'].map(k=>({id:k,n:EQBN[k]||CXT[k].n,cat:k,at:eqBas(k)})),nuevo=!D.eq.length,FA=new Map();for(const m of M){const n=(m.name||'').trim();if(n&&!eqOf(D,n)&&!pCN(n)[0]&&!FA.has(eqK(n)))FA.set(eqK(n),[n,m.cat]);}
  const de=t=>{if(T.filter(x=>x.cat===t.cat).length>1||t.cat==='otr')return [];const L=[...FA].filter(([,x])=>x[1]===t.cat);L.forEach(([k])=>FA.delete(k));return L.map(x=>x[1][0]).sort(cmpN);},ya=new Set([fold(EQAY),'sin tipo']);
  const H=T.map(t=>{const F=[['Equipo','Modelo','Sistema',...t.at.flatMap(a=>['nominal','diseño'].map(k=>`${a.n} ${k}${a.u?` (${a.u})`:''}`))]];
    if(nuevo){const ej=(s,k)=>F.push([`EJEMPLO ${t.cat==='fcu'?'FC-01':'1'}`,t.cat==='fcu'?'FWS07':'',s,...t.at.flatMap(a=>t.cat==='fcu'&&!a.g?({kW:[[2.5,2],[3,2.4]],'l/h':[[430,344],[260,206]]}[a.u]||[])[k]||['','']:['',''])]);ej('Agua enfriada',0);if(t.cat==='fcu')ej('Agua caliente',1);}
    for(const e of D.eq.filter(e=>e.t===t.id)){const ss=eqSs(D,e);(ss.length?ss:['']).forEach((s,i)=>F.push([e.r,e.mod||'',s,...t.at.flatMap(a=>{const q=(a.g?i?null:e.v['']:e.v[s])?.[a.n];return [q?.[0]??'',q?.[1]??''];})]));}
    for(const r of de(t))F.push([r,'','']);let n=eqHn(t.n)||'Tipo',i=2;while(ya.has(fold(n)))n=eqHn(t.n).slice(0,26)+` (${i++})`;ya.add(fold(n));return {n,F,si:2};});
  const S1=[...FA.values()].map(x=>x[0]).sort(cmpN);if(S1.length)H.push({n:'Sin tipo',F:[['Equipo','Tipo de equipo','Modelo','Sistema'],...S1.map(r=>[r,'','',''])],si:3});
  const tx=['Cada hoja es un tipo de equipo. Las columnas son sus atributos: se cambian en la app, en Sistemas › Tipos de equipo.','El rótulo tiene que ser idéntico al del plano. Los que ya están en el plano vienen escritos.','Una fila por equipo y sistema: un fancoil a cuatro tubos lleva dos filas, una en agua enfriada y otra en agua caliente.','Nominal es lo que da el fabricante. Diseño es lo que pide el proyecto y lo que se compara con lo medido.','Lo que es del equipo entero, como el caudal de aire, basta con ponerlo en una de sus filas.','Las celdas vacías no borran nada. Los rótulos sin rellenar no se cargan. Las filas que empiezan por EJEMPLO tampoco.','Para añadir un atributo desde aquí, pon dos columnas: «Nombre nominal (unidad)» y «Nombre diseño (unidad)».'];
  return [{n:EQAY,F:[['Cómo rellenar esta plantilla'],...tx.map((t,i)=>[`${i+1}. ${t}`]),[''],['Sistemas de la obra'],...D.sis.map(s=>[s])],an:[120],sis:[tx.length+4,tx.length+3+D.sis.length]},...H];}
const eqLibro=(D,M)=>{const H=eqHojas(D,M),[a,b]=H[0].sis;return xlsxLibro(H.map((h,i)=>({n:h.n,F:h.F,an:h.an||h.F[0].map((c,j)=>j<1?20:Math.min(30,Math.max(16,c.length*.62))),...(i?{fija:1,...(b>=a?{dv:[h.si,`'${EQAY}'!$A$${a}:$A$${b}`]}:{})}:{})})));};
function eqXlDlg(ob,file,H,fin){const D=eqD(ob),o=eqXls(H,D);if(o.err){alert(o.err);return;}const d=win('Cargar equipos','ob'),n=o.nue.length+o.cam.length;
  eqMs(ob).then(M=>{const X=eqEf(D,M),W=X.filter(([a,b])=>cxQ(a).some(q=>q.m!=null&&q.m!=='')&&cxSt(a)!==cxSt(b)),li=(L,m=12)=>L.slice(0,m).map(x=>`<li>${x}</li>`).join('')+(L.length>m?`<li>… y ${L.length-m} más</li>`:'');
    d.body.innerHTML=`<p class="meta">${esc(file.name)} · hojas leídas: ${esc(o.hoja)}. Tu archivo no se modifica. Una celda vacía no borra lo que ya hay en la app.</p>
      <p><b>${o.nue.length} equipo(s) nuevos · ${o.cam.length} cambian · ${o.ig} iguales</b></p>
      ${o.malos.length?`<h4 class="venc">${o.malos.length} equipo(s) no se cargan</h4><ul>${li(o.malos.map(([r,f,t])=>`<b>${esc(r)}</b> (${esc(f)}): ${esc(t)}`))}</ul>`:''}
      ${o.av.length?`<h4 class="venc">Avisos</h4><ul>${li(o.av.map(esc))}</ul>`:''}
      ${o.tipN.length?`<p><b>Tipos nuevos:</b> ${o.tipN.map(esc).join(', ')}</p>`:''}${o.sisN.length?`<p><b>Sistemas nuevos:</b> ${o.sisN.map(esc).join(', ')}. Comprueba que no sean uno que ya tienes, escrito de otra forma.</p>`:''}
      ${n?`<div class="tw"><table class="plt"><tr><th>Equipo</th><th>Tipo</th><th>Modelo</th><th>Sistemas</th></tr>${[...o.nue,...o.cam].slice(0,10).map(e=>`<tr><td><b>${esc(e.r)}</b></td><td>${esc(eqT(D,e)?.n||'')}</td><td>${esc(e.mod||'—')}</td><td>${esc(eqSs(D,e).join(' + ')||'sin sistema')}</td></tr>`).join('')}</table></div>${n>10?`<p class="meta">… y ${n-10} más.</p>`:''}`:''}
      ${X.length?`<p>Se actualizan <b>${X.length} ficha(s)</b> del plano. Lo medido no se toca.</p>`:''}${W.length?`<p class="venc">${W.length} con medidas cambian de resultado por el nuevo diseño: ${esc(W.slice(0,6).map(([a])=>a.name).join(', '))}${W.length>6?'…':''}.</p>`:''}
      ${o.ign.length?`<p class="meta">Columnas que no se leen, porque no dicen «nominal» ni «diseño»: ${o.ign.map(esc).join(', ')}.</p>`:''}${o.txt?`<p class="meta">${o.txt} valor(es) no son números: se guardan como texto y no se comparan con lo medido.</p>`:''}${o.vac?`<p class="meta">${o.vac} rótulo(s) sin rellenar: se quedan fuera hasta que los completes.</p>`:''}${o.sin?`<p class="meta">${o.sin} fila(s) sin rótulo de equipo no se leen.</p>`:''}`;
    d.foot.innerHTML=`<button data-a="x">Cancelar</button><span style="flex:1"></span><button class="pri" data-ok ${n?'':'disabled'}>Cargar ${n} equipo(s)</button>`;
    d.querySelector('[data-ok]').onclick=async e=>{e.target.disabled=true;const k=await eqPut(ob,D);d.close();toast(`${n} equipo(s) cargados${k?` · ${k} ficha(s) del plano al día`:''}`);fin?.();};d.showModal();});}
const eqUso=(D,t,n)=>D.eq.filter(e=>e.t===t.id&&Object.values(e.v).some(o=>o[n]?.some(x=>x!=null))).length;
function eqTipDlg(ob,id,fin){const D=eqD(ob),nu=!id,t=nu?{id:uid(),n:'',marca:'',serie:'',obs:'',cat:'otr',at:[]}:D.tip.find(x=>x.id===id),d=win(nu?'Tipo de equipo nuevo':esc(t.n),'ob'),U=nu?0:D.eq.filter(e=>e.t===t.id).length;let tc=!nu,toc=!nu;const hab=()=>eqBas(t.cat).filter(a=>!t.at.some(b=>fold(b.n)===fold(a.n))),clase=()=>{lee();if(!toc)t.at=eqBas(t.cat);body();};
  const lee=()=>{for(const k of ['n','marca','serie','obs','cat'])t[k]=d.querySelector(`[data-f=${k}]`).value.trim();d.querySelectorAll('[data-g]').forEach(s=>{const a=t.at[+s.dataset.g];if(s.value)a.g=1;else delete a.g;});d.querySelectorAll('[data-nm]').forEach(s=>{const a=t.at[+s.dataset.nm];if(s.value)a.nm=1;else delete a.nm;});};
  const add=()=>{const n=d.querySelector('[data-x=an]').value.trim().replace(/\s+/g,' '),u=d.querySelector('[data-x=au]').value.trim();if(!n)return true;if(t.at.some(a=>fold(a.n)===fold(n))){toast('Ese atributo ya está');return false;}t.at.push(eqAt(n,u));toc=true;return true;};
  const body=()=>{d.body.innerHTML=`${lab('Nombre del tipo',inp('n',t.n,'placeholder="Ej.: Fancoil, UTA tipo 1, Enfriadora"'))}<div class="two">${lab('Marca',inp('marca',t.marca,'placeholder="Ej.: Daikin"'))}${lab('Serie',inp('serie',t.serie,'placeholder="Ej.: FWS"'))}</div>${lab('Qué lo distingue',inp('obs',t.obs,'placeholder="Ej.: caudal constante, caudal variable, free-cooling"'))}${lab('Lista de comprobaciones que usa',sel('cat',Object.entries(CXT).map(([k,v])=>[k,v.n]),t.cat))}
    <fieldset><legend>Atributos (${t.at.length})</legend><p class="meta">Cada equipo de este tipo llevará su valor nominal y su valor de diseño. El diseño es lo que se compara con lo medido.</p>${t.at.map((a,i)=>{const n=eqUso(D,t,a.n);return `<div class="inrow" style="align-items:center"><span style="flex:1"><b>${esc(a.n)}</b> <small class="meta">${esc(a.u||'sin unidad')}${n?` · ${n} equipo(s)`:''}</small></span><select data-g="${i}" style="width:auto" ${n?'disabled title="Ya hay equipos con este dato"':''}><option value="">Uno por sistema</option><option value="1" ${a.g?'selected':''}>Uno por equipo</option></select><select data-nm="${i}" style="width:auto" title="Si se mide en las pruebas o es solo un dato"><option value="">Se mide</option><option value="1" ${a.nm?'selected':''}>Solo dato</option></select><button data-aq="${i}" class="q" title="Quitar"><svg class="ic"><use href="#i-x"/></svg></button></div>`;}).join('')}
      ${hab().length?`<div><small class="meta">Habituales en esta clase de equipo:</small> ${hab().map(a=>`<button data-h="${esc(a.n)}">+ ${esc(a.n)}</button>`).join(' ')}</div>`:''}<div class="inrow"><input data-x="an" placeholder="Atributo. Ej.: Caudal de agua"><input data-x="au" placeholder="Unidad" style="flex:0 0 90px;min-width:0"><button data-b="add">Añadir</button></div></fieldset>`;};
  d.foot.innerHTML=`${nu?'':'<button class="dan" data-b="del">Eliminar</button>'}<span style="flex:1"></span><button data-a="x">Cancelar</button><button class="pri" data-b="ok">Guardar</button>`;
  d.addEventListener('change',e=>{const f=e.target.dataset.f;if(f==='cat'){tc=true;clase();}if(f==='n'&&!tc){const c=d.querySelector('[data-f=cat]'),v=eqCat(e.target.value);if(c.value!==v){c.value=v;clase();}}});
  d.addEventListener('click',async e=>{const b=e.target.closest('button');if(!b||b.dataset.a)return;const x=b.dataset;
    if(x.b==='add'){lee();if(!d.querySelector('[data-x=an]').value.trim()){d.querySelector('[data-x=an]').focus();toast('Escribe el nombre del atributo');return;}if(add()){body();d.querySelector('[data-x=an]').focus();}return;}
    if(x.h){lee();toc=true;t.at.push(eqBas(t.cat).find(a=>a.n===x.h));body();return;}
    if(x.aq){lee();toc=true;const a=t.at[+x.aq],n=eqUso(D,t,a.n);if(n&&!confirm(`${n} equipo(s) tienen dato de «${a.n}». Se borra de todos. ¿Quitarlo?`))return;t.at.splice(+x.aq,1);for(const q of D.eq)if(q.t===t.id)for(const v of Object.values(q.v))delete v[a.n];body();return;}
    if(x.b==='del'){if(U){alert(`${U} equipo(s) son de este tipo. Cámbialos antes de tipo.`);return;}if(!confirm(`¿Eliminar el tipo «${t.n}»?`))return;D.tip=D.tip.filter(q=>q!==t);await eqPut(ob,D);d.close();fin?.();return;}
    if(x.b==='ok'){lee();if(!add())return;const y=!t.n?'Escribe el nombre del tipo':D.tip.some(q=>q!==t&&fold(q.n)===fold(t.n))?'Ya hay un tipo con ese nombre':'';if(y){const i=d.querySelector('[data-f=n]');i.classList.add('falta');i.focus();toast(y);return;}if(nu)D.tip.push(t);await eqPut(ob,D);d.close();toast('Tipo guardado');fin?.(t.id);}});
  body();d.vig(()=>[...d.querySelectorAll('input,select')].map(i=>i.value).join('|')+t.at.length);d.showModal();}
function eqEqDlg(ob,r,fin){const D=eqD(ob),e0=eqOf(D,r);if(!D.tip.length){alert('Crea antes un tipo de equipo, por ejemplo Fancoil.');return eqTipDlg(ob,'',()=>eqEqDlg(ob,r,fin));}
  const e=e0||{r:r||'',t:(D.tip.find(t=>t.cat===eqCat(r))||D.tip[0]).id,mod:'',v:{}},d=win(e0?esc(e.r):'Equipo nuevo','ob');let CE=[],mal=0;
  const lee=()=>{e.r=d.querySelector('[data-f=r]').value.trim().replace(/\s+/g,' ');e.mod=d.querySelector('[data-f=mod]').value.trim();mal=0;d.querySelectorAll('[data-i]').forEach(i=>{const [s,n,k]=CE[+i.dataset.i],w=i.value.trim(),z=parseNum(w);i.classList.remove('falta');if(k&&w&&(Number.isNaN(z)||z<0)){mal++;i.classList.add('falta');return;}const v=!w?null:Number.isNaN(z)?w:z,o=e.v[s]??={},q=o[n]??=[null,null];if(eqN(q[k])!==w)q[k]=v;if(q[0]==null&&q[1]==null)delete o[n];if(!s&&!Object.keys(o).length)delete e.v[s];});};
  const tab=(s,A,ti)=>A.length?`<h4>${esc(ti)}</h4><div class="tw li"><table class="plt"><tr><th>Atributo</th><th>Nominal</th><th>Diseño</th></tr>${A.map(a=>`<tr><td>${esc(a.n)} <small class="meta">${esc(a.u||'')}</small></td>${[0,1].map(k=>`<td><input data-i="${CE.push([s,a.n,k])-1}" value="${esc(eqN(e.v[s]?.[a.n]?.[k]))}" ${k?'inputmode="decimal"':''} style="min-width:80px"></td>`).join('')}</tr>`).join('')}</table></div>`:'';
  const body=()=>{CE=[];eqNorm(D,e);const t=eqT(D,e),ss=eqSs(D,e),A=t?.at||[],y=d.body.scrollTop;d.body.innerHTML=`<div class="two">${lab('Rótulo, igual que en el plano',inp('r',e.r,'placeholder="Ej.: FC-01"'))}${lab('Tipo de equipo',sel('t',D.tip.map(t=>[t.id,t.n]),e.t))}</div>${lab('Modelo'+(t&&(t.marca||t.serie)?` · ${esc([t.marca,t.serie].filter(Boolean).join(' '))}`:''),inp('mod',e.mod,'list="dlEqMo" placeholder="Ej.: FWS07"')+dl('dlEqMo',uniqL(D.eq.filter(x=>x.t===e.t).map(x=>x.mod))))}
    <fieldset><legend>Sistemas</legend><p class="meta">Uno o varios. Un fancoil a cuatro tubos va en agua enfriada y en agua caliente.</p><div class="chips">${D.sis.map((s,i)=>`<button data-s="${i}" class="${s in e.v?'on':''}">${esc(s)}</button>`).join('')}</div></fieldset>
    ${A.length?(ss.length?ss.map(s=>tab(s,A.filter(a=>!a.g),s)).join('')+tab('',A.filter(a=>a.g),'Del equipo'):tab('',A,'Datos')):`<p class="meta">«${esc(t?.n||'')}» todavía no tiene atributos. Añádelos en Tipos de equipo.</p>`}`;d.body.scrollTop=y;};
  d.foot.innerHTML=`${e0?'<button class="dan" data-b="del">Quitar de la lista</button>':''}<span style="flex:1"></span><button data-a="x">Cancelar</button><button class="pri" data-b="ok">Guardar</button>`;
  d.addEventListener('change',x=>{if(x.target.dataset.f==='t'){lee();e.t=x.target.value;body();}});
  d.addEventListener('click',async x=>{const b=x.target.closest('button');if(!b||b.dataset.a)return;
    if(b.dataset.s){lee();const s=D.sis[+b.dataset.s];if(s in e.v){if(Object.values(e.v[s]).some(q=>q.some(z=>z!=null))&&!confirm(`Se borran los datos de «${s}» de este equipo. ¿Quitar el sistema?`))return;delete e.v[s];}else e.v[s]={};body();return;}
    if(b.dataset.b==='del'){if(!confirm(`¿Quitar ${e.r} de la lista? Sus fichas del plano y lo medido se conservan.`))return;D.eq=D.eq.filter(q=>q!==e);await eqPut(ob,D);d.close();fin?.();return;}
    if(b.dataset.b==='ok'){lee();if(mal){toast('El diseño tiene que ser un número (usa coma para los decimales)');return;}const y=!e.r?'Escribe el rótulo':D.eq.some(q=>q!==e&&eqK(q.r)===eqK(e.r))?'Ya hay un equipo con ese rótulo':'';if(y){const i=d.querySelector('[data-f=r]');i.classList.add('falta');i.focus();toast(y);return;}
      if(e0&&eqK(r)!==eqK(e.r)){const n=(await eqMs(ob)).filter(m=>eqK(m.name)===eqK(r)).length;if(n&&!confirm(`${n} ficha(s) del plano siguen llamándose «${r}» y dejan de estar unidas a este equipo. ¿Cambiar el rótulo?`))return;}
      if(!e0)D.eq.push(e);await eqPut(ob,D);d.close();toast(`${e.r} guardado`);fin?.();}});
  body();d.vig(()=>[...d.querySelectorAll('input,select')].map(i=>i.value).join('|')+Object.keys(e.v).join());d.showModal();}
async function eqDlg(ob,ab='eq'){ob=ancestors(ob||'').pop()?.id;if(!ob){alert('Este plano no está en ninguna obra. Muévelo a la carpeta de su obra: la lista de equipos se guarda en ella.');return;}
  const d=win(`Equipos de ${esc(fById(ob).name)}`,'ob');let D,M,C,bq='';const lee=async()=>{D=eqD(ob);M=await eqMs(ob);C=new Map();for(const m of M){const k=eqK(m.name);C.set(k,(C.get(k)||0)+1);}},ref=async()=>{await lee();body();},pos=k=>C.get(eqK(k))||0,fal=()=>uniqL(M.map(m=>(m.name||'').trim())).filter(n=>!eqOf(D,n)&&!pCN(n)[0]);
  const body=()=>{const y=d.body.scrollTop,F=ab==='eq'?fal():[],sr=ab==='eq'?M.filter(m=>!(m.name||'').trim()).length:0;
    d.body.innerHTML=`<div class="inrow" style="margin-bottom:10px">${[['sis',`Sistemas (${D.sis.length})`],['tip',`Tipos de equipo (${D.tip.length})`],['eq',`Equipamiento (${D.eq.length})`]].map(([k,t])=>`<button data-t="${k}" class="${k===ab?'pri':''}" style="flex:1">${t}</button>`).join('')}</div>`+(ab==='sis'?`<p class="meta">Un equipo puede estar en varios. La hoja para firmar sale por sistema.</p><div data-lp>${D.sis.map((s,i)=>{const n=D.eq.filter(e=>s in e.v).length;return `<div class="inrow"><span style="flex:1"><b>${esc(s)}</b> <small class="meta">${n?n+' equipo(s)':'sin equipos'}</small></span><button data-sq="${i}" class="q" title="Quitar"><svg class="ic"><use href="#i-x"/></svg></button></div>`;}).join('')}</div><div class="inrow" style="margin-top:10px"><input data-x="s" placeholder="Sistema nuevo"><button data-b="s">Añadir</button></div>`
      :ab==='tip'?`<p class="meta">Marca, serie y los atributos que interesan de cada clase de equipo.</p>${D.tip.map(t=>`<div class="inrow"><button class="plo" data-ti="${esc(t.id)}" style="flex:1"><span><b>${esc(t.n)}</b><small>${esc([[t.marca,t.serie].filter(Boolean).join(' ')||'marca sin indicar',t.obs,D.eq.filter(e=>e.t===t.id).length+' equipo(s)',t.at.length+' atributo(s)'].filter(Boolean).join(' · '))}</small></span></button></div>`).join('')||'<p class="meta">Aún no hay tipos. Se crean solos al cargar el Excel o con el botón de abajo.</p>'}<div class="inrow"><button data-b="t">Añadir tipo de equipo</button><button data-b="ds">Descargar plantilla con estos atributos</button></div>`
      :`<div class="inrow"><button data-b="xl" class="pri">Cargar archivo Excel</button><button data-b="ds">Descargar plantilla</button><button data-b="e">Añadir a mano</button></div>
        ${F.length?`<details ${D.eq.length?'':'open'}><summary style="padding:10px 0;cursor:pointer"><b class="venc">Sin asignar: ${F.length} rótulo(s) del plano no están en la lista</b></summary><div>${F.slice(0,60).map(n=>`<button data-ea="${esc(n)}">${esc(n)} (${pos(n)})</button>`).join(' ')}${F.length>60?` … y ${F.length-60} más`:''}</div></details>`:''}${sr?`<p class="venc">${sr} ficha(s) del plano sin rótulo.</p>`:''}
        ${D.eq.length>8?`<input data-x="bq" value="${esc(bq)}" placeholder="Buscar equipo, tipo, modelo o sistema…" style="margin:8px 0">`:''}<div data-lp>${D.eq.map(e=>`<div class="inrow"><button class="plo" data-er="${esc(e.r)}" style="flex:1"><span><b>${esc(e.r)}</b><small>${esc([eqTx(D,e),eqSs(D,e).join(' + ')||'sin sistema'].join(' · '))} · ${pos(e.r)?pos(e.r)+' en plano':'no está en ningún plano'}</small></span></button></div>`).join('')||'<p class="meta">Aún no hay equipos.</p>'}</div>`);d.body.scrollTop=y;fil();};
  const fil=()=>{const w=fold(bq).split(/\s+/).filter(Boolean);if(ab==='eq')d.querySelectorAll('[data-lp]>.inrow').forEach(r=>{const t=fold(r.textContent);r.style.display=w.every(x=>t.includes(x))?'':'none';});};
  d.addEventListener('input',e=>{if(e.target.dataset.x==='bq'){bq=e.target.value;fil();}});d.foot.innerHTML='<span style="flex:1"></span><button class="pri" data-a="x">Listo</button>';
  d.addEventListener('click',async ev=>{const b=ev.target.closest('button');if(!b||b.dataset.a)return;const x=b.dataset;
    if(x.t){ab=x.t;body();return;}if(x.b==='t'||x.ti)return eqTipDlg(ob,x.ti||'',ref);if(x.b==='e'||x.er||x.ea)return eqEqDlg(ob,x.er||x.ea||'',ref);
    if(x.sq){const s=D.sis[+x.sq],n=D.eq.filter(e=>s in e.v).length;if(n){alert(`${n} equipo(s) están en «${s}»: no se puede quitar.`);return;}D.sis.splice(+x.sq,1);await eqPut(ob,D);return ref();}
    if(x.b==='s'){const i=d.querySelector('[data-x=s]'),s=i.value.trim().replace(/\s+/g,' ').replace(/[;+]/g,'/').slice(0,80);if(!s||D.sis.some(q=>fold(q)===fold(s))){i.focus();toast(s?'Ese sistema ya está':'Escribe el nombre del sistema');return;}D.sis.push(s);await eqPut(ob,D);return ref();}
    if(x.b==='ds'){if(!D.tip.length)toast('Sin tipos definidos: la plantilla lleva los más habituales');download(await eqLibro(D,M),'Plantilla de equipos.xlsx');return;}
    if(x.b==='xl'){const i=document.createElement('input');i.type='file';i.accept='.xlsx,.xlsm,.csv,application/vnd.openxmlformats-officedocument.spreadsheetml.sheet,text/csv';i.style.display='none';document.body.appendChild(i);i.onchange=async()=>{const f=i.files[0];i.remove();if(f)await eqAbre(ob,f,ref);};i.addEventListener('cancel',()=>i.remove());i.click();}});
  await ref();d.showModal();return d;}
async function eqAbre(ob,f,fin){let H;try{H=await xlsxRead(f);}catch(e){console.warn('excel',e);alert(`No se ha podido leer «${f.name}»: ${e.message}.`);return;}eqXlDlg(ob,f,H,fin);}
// lo que la lista sabe del equipo, dentro de su ficha
function eqFicha(m){const ob=obraOf(m.planId);if(!ob||!(m.name||'').trim())return '';const D=eqD(ob),e=eqOf(D,m.name);
  if(!e){const z=eqZ(m.name),p=z&&D.eq.find(q=>eqZ(q.r)===z);return p?`<p class="venc">«${esc(m.name)}» no está en la lista, pero sí «${esc(p.r)}». <button data-eqn="${esc(p.r)}">Usar ${esc(p.r)}</button></p>`:D.eq.length||D.tip.length?`<p class="meta">Este rótulo no está en la lista de equipos de la obra. <button data-eqe="${esc(m.name)}">Añadirlo</button></p>`:'';}
  const t=eqT(D,e),A=t?.at||[],G=['',...eqSs(D,e)].map(s=>[s,A.filter(a=>e.v[s]?.[a.n])]).filter(x=>x[1].length),aj=m.sis&&m.sis!==eqSs(D,e).join(' + ')&&eqSs(D,e).length;
  return `<div class="card" style="margin:8px 0"><div style="display:flex;gap:8px;align-items:center"><b style="flex:1">${esc(eqTx(D,e))}${t?.obs?` <small class="meta">${esc(t.obs)}</small>`:''}</b><button data-eqe="${esc(e.r)}">Editar datos</button></div>${G.length?`<table class="cxm"><tr><th>Dato</th><th class="n">Nominal</th><th class="n">Diseño</th></tr>${G.map(([s,L])=>(eqSs(D,e).length?`<tr><td colspan="3"><b>${esc(s||'Del equipo')}</b></td></tr>`:'')+L.map(a=>`<tr><td>${esc(a.n)} <span class="meta">${esc(a.u||'')}</span></td>${[0,1].map(k=>`<td class="n">${esc(eqN(e.v[s][a.n][k]))||'—'}</td>`).join('')}</tr>`).join('')).join('')}</table>`:'<p class="meta">Sin datos nominales ni de diseño.</p>'}${aj?`<p class="venc">En la lista está en: ${esc(eqSs(D,e).join(' + '))}. Aquí pone «${esc(m.sis)}».</p>`:''}</div>`;}
// el mismo cuadro, para el informe: nominal, diseño y lo medido
function eqTab(m,c){const I=eqInf(m,c);if(!I)return '';const D=c?.get(obraOf(m.planId))||eqD(obraOf(m.planId)),e=eqOf(D,m.name),t=eqT(D,e),ss=eqSs(D,e),Q=cxQ(m);
  const G=['',...ss].map(s=>[s,(t?.at||[]).filter(a=>e.v[s]?.[a.n]?.some(x=>x!=null))]).filter(x=>x[1].length);
  const md=(s,a)=>{if(a.nm)return 'solo dato';const q=Q.find(q=>fold(q.n)===fold(a.n)&&(q.s||'')===s);return !q?'—':q.na?'N/A':q.m!=null?eqN(q.m):q.d!=null?'<i>pendiente</i>':'—';};
  return `<br><b>${esc(I.tx)}</b>${t?.obs?` · ${esc(t.obs)}`:''}${G.length?sumTable(G.map(([s,L])=>(ss.length&&G.length>1?`<tr class="sub"><td colspan="4">${esc(s||'Del equipo')}</td></tr>`:'')+L.map(a=>`<tr><td>${esc(a.n)}${a.u?` (${esc(a.u)})`:''}</td>${[0,1].map(k=>`<td class="n">${esc(eqN(e.v[s][a.n][k]))||'—'}</td>`).join('')}<td class="n">${md(s,a)}</td></tr>`).join('')).join(''),['Características técnicas','Nominal','Diseño','Medido']):'<br>Sin datos nominales ni de diseño.'}`;}
const eqInf=(m,c)=>{const o=obraOf(m.planId);let D=c?.get(o);if(!D){D=eqD(o);c?.set(o,D);}const e=eqOf(D,m.name);if(!e)return null;const t=eqT(D,e);return {tipo:t?.n||'',marca:t?.marca||'',serie:t?.serie||'',mod:e.mod||'',tx:eqTx(D,e),nom:['',...eqSs(D,e)].flatMap(s=>(t?.at||[]).filter(a=>e.v[s]?.[a.n]?.[0]!=null).map(a=>`${a.n}${s?' ('+s+')':''} ${eqN(e.v[s][a.n][0])} ${a.u||''}`.trim()))};};
/* ---------- Medidas de comisionado en tabla ---------- */
async function cxTab(){if(!S.plan){toast('Abre primero un plano');return;}const con=()=>S.marks.filter(m=>m.mod==='cx'&&cxQ(m).length);if(!con().length){toast('En este plano no hay equipos con medidas');return;}
  const d=win('Medidas en tabla','plw'),E=new Map(),F={t:'',z:'',n:''},mal=new Set(),q=(m,j)=>(E.get(m.id)||cxQ(m))[j],U=(L,f)=>[...new Set(L.map(f))].sort(cmpN);
  {const g={};for(const m of con())g[m.cat]=(g[m.cat]||0)+1;F.t=Object.entries(g).sort((a,b)=>b[1]-a[1])[0][0];const Z=U(con().filter(m=>m.cat===F.t),m=>m.zona||'');F.z=Z.length>1?Z[0]:'*';}
  const filas=()=>con().filter(m=>m.cat===F.t&&(F.z==='*'||(m.zona||'')===F.z)&&(!F.n||m.name===F.n)).sort((a,b)=>cmpN(a.name||'~',b.name||'~')||a.n-b.n),kQ=Q=>{const c={};return Q.map(x=>{const k=[x.n,x.u,x.s||''].join('\u0001');c[k]=(c[k]||0)+1;return k+'\u0001'+c[k];});},jx=(m,c)=>kQ(cxQ(m)).indexOf(c.id),cols=L=>[...new Set(L.flatMap(m=>kQ(cxQ(m))))].map((id,j)=>{const [n,u,s]=id.split('\u0001');return {j,n,u,s,id};}),val=v=>v==null||v===''?'':fnum(v,v%1?2:0),
    dv=(m,x)=>{const v=qDev(x),t=cxTolOf(m);return v==null?'—':`<b style="color:${qFu(x,t)?'#dc2626':'#16a34a'}">${v>0?'+':''}${fnum(v*100,1)} %</b>`;};
  const body=()=>{const T=con(),L0=T.filter(m=>m.cat===F.t),Z=U(L0,m=>m.zona||'');if(F.z!=='*'&&!Z.includes(F.z))F.z='*';const N=U(L0.filter(m=>F.z==='*'||(m.zona||'')===F.z),m=>m.name||'').filter(Boolean);if(F.n&&!N.includes(F.n))F.n='';const L=filas(),C=cols(L),y=d.body.scrollTop;
    d.body.innerHTML=`<div class="three">${lab('Tipo',sel('t',U(T,m=>m.cat).map(k=>[k,CXT[k]?.n||k]),F.t))}${lab('Zona',sel('z',[['*','Todas'],...Z.map(z=>[z,z||'(sin zona)'])],F.z))}${lab('Rótulo',sel('n',[['','Todos'],...N.map(n=>[n,n])],F.n))}</div>${lab('Quién mide',`<input data-x="who" value="${esc(d.who??(localStorage.getItem('cxWho')||''))}">`)}
      <p class="meta">${L.length} equipo(s) · Intro pasa al de abajo · Con el diseño se copia a los que lo tienen vacío: filtra antes por rótulo si no llevan todos el mismo.</p>
      <div class="tw"><table class="plt"><tr><th>Nº</th><th>Equipo</th>${C.map(c=>`<th style="white-space:normal">Diseño<br>${esc(qn(c))} (${esc(c.u)}) <button data-dw="${esc(c.id)}" title="Copiar el primer diseño escrito a los vacíos">↓</button></th><th style="white-space:normal">Medido<br>${esc(qn(c))}</th><th class="n">Desv.</th>`).join('')}</tr>${L.map(m=>`<tr data-m="${esc(m.id)}"><td>${m.n}</td><td style="white-space:nowrap">${esc(m.name||'(sin rótulo)')}${F.z==='*'?`<br><small>${esc(m.zona||'')}</small>`:''}</td>${C.map(c=>{const j=jx(m,c),x=q(m,j);return !x?'<td></td><td></td><td></td>':x.na?'<td colspan="3" class="meta">N/A</td>':`<td><input data-c="${c.j}:d" data-j="${j}" ${x.l?'readonly title="Viene de la lista de equipos de la obra"':''} inputmode="decimal" value="${val(x.d)}"></td><td><input data-c="${c.j}:m" data-j="${j}" inputmode="decimal" value="${val(x.m)}"></td><td class="n" data-v="${j}">${dv(m,x)}</td>`;}).join('')}</tr>`).join('')}</table></div>`;d.body.scrollTop=y;pie();};
  const pie=()=>{const b=d.foot.querySelector('[data-b=ok]');b.textContent=E.size?`Guardar ${E.size} equipo(s)`:'Guardar';b.disabled=!E.size;},pon=(m,j,k,v)=>{if(!E.has(m.id))E.set(m.id,clone(cxQ(m)));const x=E.get(m.id)[j];if(v==null)delete x[k];else x[k]=v;if(JSON.stringify(E.get(m.id))===JSON.stringify(cxQ(m)))E.delete(m.id);};
  d.foot.innerHTML='<span style="flex:1"></span><button data-a="x">Cerrar</button><button class="pri" data-b="ok" disabled>Guardar</button>';
  const lee=i=>{const tr=i.closest('tr'),m=S.marks.find(x=>x.id===tr.dataset.m),j=i.dataset.j,k=i.dataset.c.split(':')[1],id=m.id+i.dataset.c,v=parseNum(i.value);if(Number.isNaN(v)||v<0){mal.add(id);i.style.borderColor='#dc2626';return;}mal.delete(id);i.style.borderColor='';if((q(m,+j)[k]??null)!==v)pon(m,+j,k,v);tr.querySelector(`[data-v="${j}"]`).innerHTML=dv(m,q(m,+j));pie();};
  d.addEventListener('input',e=>{if(e.target.dataset.c)lee(e.target);else if(e.target.dataset.x==='who')d.who=e.target.value;});
  d.addEventListener('change',e=>{const f=e.target.dataset.f;if(e.target.dataset.c)lee(e.target);else if(f){if(mal.size){alert('Hay una medida que no es un número válido. Corrígela antes de cambiar de filtro.');e.target.value=F[f];return;}F[f]=e.target.value;if(f==='t'){F.z='*';F.n='';}body();}});
  d.addEventListener('keydown',e=>{if(e.key!=='Enter'||!e.target.dataset.c)return;e.preventDefault();const I=[...d.querySelectorAll(`[data-c="${e.target.dataset.c}"]`)],n=I[I.indexOf(e.target)+1];if(n){n.focus();n.select();}});
  d.addEventListener('click',async e=>{const w=e.target.closest('[data-dw]');
    if(w){const c=cols(filas()).find(c=>c.id===w.dataset.dw),L=filas().filter(m=>{const x=q(m,jx(m,c));return x&&!x.na;}),o=L.find(m=>q(m,jx(m,c)).d>0);if(!o){toast('Escribe antes el diseño de un equipo');return;}const v=q(o,jx(o,c)).d,X=L.filter(m=>q(m,jx(m,c)).d==null),rt=U([o,...X],m=>m.name||'(sin rótulo)');if(!X.length){toast('Todos tienen ya su diseño');return;}
      if(rt.length>1&&!confirm(`Hay equipos con rótulos distintos: ${rt.slice(0,6).join(', ')}${rt.length>6?'…':''}.\n\n¿Poner a los ${X.length} vacíos el mismo diseño, ${val(v)} ${c.u}?`))return;X.forEach(m=>pon(m,jx(m,c),'d',v));body();toast(`Diseño ${val(v)} ${c.u} en ${X.length} equipo(s)`);return;}
    const b=e.target.closest('[data-b=ok]');if(!b||b.disabled)return;if(mal.size){alert('Hay una medida que no es un número válido (usa coma para los decimales).');return;}b.disabled=true;const who=(d.who??(localStorage.getItem('cxWho')||'')).trim();
    const N=[...E].map(([id,Q])=>{const an=S.marks.find(m=>m.id===id);if(!an)return null;const y=clone({...an,photos:[]});y.photos=an.photos;y.cx??={};y.cx.pru??={};y.cx.pru.q=Q;y.tol=cxTolOf(an);cxRastro(an,y,who);if(cxPhSt(y,'pru')==='ok'){y.cx.pru.d??=today();y.cx.pru.who=who;}else delete y.cx.pru.d;y.updated=Date.now();return y;}).filter(Boolean);
    try{await dbBatch(N.map(v=>({s:'marks',v})));}catch(x){pie();throw x;}localStorage.setItem('cxWho',who);S.marks=await dbByPlan(S.plan.id);E.clear();updInfo();renderList();drawMarks();body();const nc=N.filter(m=>cxNC(m).length).length;toast(`${N.length} equipo(s) guardados${nc?` · ${nc} no conforme(s)`:''}`);});
  d.vig(()=>E.size||mal.size?'x':'');body();d.showModal();}
/* ---------- Criterio de aislamiento de conducto de la obra ---------- */
async function aisSet(ob,k,v){const f=fById(ob),a={...f.aisl,[k]:v};for(const x in a)if(!a[x])delete a[x];if(k==='jun'){await gFol([{...f,aisl:a}]);await aisSync();toast(v?'El aislamiento se da por hecho con su chapa':'El aislamiento se da por hecho con sus órdenes');return;}
  const old=pzMin(ob),nu={...old,eq:v},ids=new Set(S.plans.filter(p=>ancestors(p.folderId).pop()?.id===ob).map(p=>p.id)),N=[];let t0=0,t1=0;
  for(const m of await allMarks()){if(!ids.has(m.planId)||!aisC(m))continue;const r=pzCalc(m.pieza,nu);if(r.err||r.at==null)continue;t0+=m.pieza.at;t1+=r.at;if(r.at!==m.pieza.at)N.push({...m,pieza:{...m.pieza,at:r.at},updated:Date.now(),ts:Date.now()});}
  if(N.length&&!confirm(`Aislamiento de conducto en «${f.name}»\n${v?'Los mismos m² que la chapa':'Calculado con la medida exterior'}\n\nCambian ${N.length} pieza(s) ya medidas: de ${fnum(q2(t0))} m² a ${fnum(q2(t1))} m² de aislamiento. La chapa no cambia, y lo ya certificado tampoco.\n\nNo se puede deshacer con ↶, pero puedes volver a cambiarlo aquí. ¿Cambiarlo?`))return;
  await fPut([['folders',{...f,aisl:a,ts:Date.now()}],...N.map(m=>['marks',m])]);Object.assign(f,{aisl:a});for(const id of new Set(N.map(m=>m.planId))){touchData(id);if(US.pid===id){US.st=[];US.re=[];updUndo();}US.by.delete(id);}
  if(S.plan&&ids.has(S.plan.id)){S.marks=await dbByPlan(S.plan.id);updInfo();renderList();updMeas();drawMarks();}await aisSync();toast('Criterio de aislamiento cambiado'+(N.length?` · ${N.length} pieza(s) recalculadas`:''));}
/* ---------- Mínimo por pieza de la obra ---------- */
async function minSet(ob,nu){const f=fById(ob),old=pzMin(ob);if(old.m2===nu.m2&&old.ml===nu.ml){toast('Es el mínimo que ya había');return false;}
  const ids=new Set(S.plans.filter(p=>ancestors(p.folderId).pop()?.id===ob).map(p=>p.id)),N=[],T={};let cer=0,man=0;
  for(const m of await allMarks()){if(m.mod!=='med'||!m.pieza||!ids.has(m.planId))continue;const a=pzCalc(m.pieza,old),r=pzCalc(m.pieza,{...nu,eq:old.eq});if(a.err||r.err||a.total===r.total)continue;if(m.cant==null||Math.abs(m.cant-m.pieza.total)>.005){man++;continue;}if(certSum(m)){cer++;continue;}
    const c=r.total,e=m.ejec==null?m.ejec:Math.abs(m.ejec-m.cant)<.005?c:q2(m.ejec*c/m.cant);T[r.ud]=(T[r.ud]||0)+c-m.cant;N.push({...m,cant:c,ejec:e,pieza:{...m.pieza,total:r.total,sp:r.sp,...(r.at!=null?{at:r.at}:{})},updated:Date.now(),ts:Date.now()});}
  const tx=n=>`chapa ${n.m2?nf(n.m2)+' m²':'sin mínimo'}, circular ${n.ml?nf(n.ml)+' ml':'sin mínimo'}`;
  if(!confirm(`Mínimo por pieza en «${f.name}»\nAhora: ${tx(old)}\nNuevo: ${tx(nu)}\n\n${N.length?`Cambian ${N.length} pieza(s) ya medidas: ${Object.entries(T).map(([u,v])=>(v>0?'+':'')+fnum(q2(v))+' '+u).join(' y ')}.`:'No cambia ninguna pieza ya medida.'}${cer?`\n${cer} pieza(s) ya certificadas NO se tocan.`:''}${man?`\n${man} con la cantidad corregida a mano NO se tocan.`:''}\n\nNo se puede deshacer con ↶. ¿Cambiarlo?`))return false;
  f.min=nu;await fPut([['folders',{...f,ts:Date.now()}],...N.map(m=>['marks',m])]);for(const id of new Set(N.map(m=>m.planId))){touchData(id);if(US.pid===id){US.st=[];US.re=[];updUndo();}US.by.delete(id);}
  if(S.plan&&ids.has(S.plan.id)){S.marks=await dbByPlan(S.plan.id);updInfo();renderList();updMeas();drawMarks();}toast(`Mínimo cambiado · ${N.length} pieza(s) recalculadas`);return true;}
const enPartes=(ids,f,cub)=>recs('ord').filter(o=>ids.has(o.planId)&&(!porPlano(o)||['ml','m²'].includes(o.ud)&&esAis(o))&&o.est!=='can').sort((a,b)=>cmpN(a.cod,b.cod)).map(o=>[o,q2(sum([...qHasta(o,f).values()])-(cub?.get(o.id)||0))]).filter(x=>x[1]>(cub?.has(x[0].id)?.05:0)).map(([o,q])=>`${o.cod} ${o.des||cat(o.cat).n}: ${nf(q)} ${o.ud}`);
window.PL={VER,otroPlano,verPlano,eqDlg,eqEqDlg,eqAp,eqD,eqPut,eqMerge,eqSan,eqFicha,eqTab,eqInf,eqXls,eqHojas,eqLibro,eqAbre,conDlg,xlAbre,empFilas,fijaObras,empSigue,obraDlg,obDatos,obFalta,empAdd,zOffer,aisDlg,aisSync,aisEj,aisFalta,aisSet,cqSet,cxTab,minSet,otAis:id=>{const o=R.get(id);return o?.k==='ord'&&esAis(o);},enPartes,otTxt:id=>{const o=R.get(id);return o?.k==='ord'?`${o.cod} · ${o.des||cat(o.cat).n}`:'';},lay,setLay(k,v){lay[k]=v;layS();},down,move,up,draw,drawTop,drawSeg,tag,udOt:id=>{const o=R.get(id);return o?.k==='ord'?o.ud:'';},fillMark,readMark,beforeSave,changed,load,reload,daily,fresh,split:splitZ,uds:id=>UN.get(id),
  // cambia un plano por otro en todo lo de planificación (traspaso a una revisión nueva)
  mudar(a,b){const f=v=>{if(Array.isArray(v))return v.map(f);if(!v||typeof v!=='object')return v;const o={};for(const k in v)o[k]=(k==='p'||k==='planId')&&v[k]===a?b:f(v[k]);return o;},L=[];for(const r of R.values()){const n=f(r);if(JSON.stringify(n)!==JSON.stringify(r))L.push(n);}return L;},
  get pid(){return pid;},
  onMod(){clearT();selOn=false;SEL.clear();view();if(S.mod==='pln'||S.mod==='seg')fresh().then(()=>{view();if(S.plan)drawMarks();});},
  onMode(m){if(m!=='pl-edi'&&T.r&&T.H.length&&T.h==null&&S.plan?.regions?.some(r=>r.id===T.r.id)){edSave().then(n=>{drawMarks();toast('Contorno guardado'+(n?` · también ${n} zona(s) vecina(s)`:''));});}   // salir por otro botón no pierde el ajuste
    if(m.startsWith('pl-')&&VW.v==='sub'){VW.v='plano';view();}if(!m.startsWith('pl-'))clearT();else{if(m!=='pl-cut'&&m!=='pl-edi')clearT();T.v=null;$('#hint').textContent=HINT[m]+(S.pencil?' · dedos: mover y zoom':' · 2 dedos: mover y zoom');document.body.classList.add('drawing');}if(S.mod==='pln'){nav();bar();}},
  isZ:n=>!!n&&(S.plan?.regions||[]).some(r=>r.pl&&r.name===n),
  // una copia manipulada o de otra versión no debe traer estados desconocidos
  fix(r){if(r.k==='ord'){r.est=EST0[r.est]||r.est;if(!Object.hasOwn(EST,r.est))r.est='pla';r.z??=[];}for(const q of [...(r.k==='ord'?r.z:[]),...(r.par||[])])if(!Object.hasOwn(ZE,q.est))q.est='pen';if(r.k==='rut')r.par??=[];if(r.k==='uni')r.z??=[];},
  otName:id=>R.get(id)?.cod||'(orden borrada)',cnt(){const c={};for(const o of recs('ord'))for(const p of new Set(o.z.map(z=>z.p)))c[p]=(c[p]||0)+1;return c;},
  planUse(id,Z){const L=recs('ord').filter(o=>o.z.some(z=>z.p===id&&(!Z||Z.has(z.r))));return L.length?`\n\n${Z?'Las zonas de la hoja':'Sus zonas'} están en ${L.length} orden(es) de Planificación (${L.slice(0,6).map(o=>o.cod).join(', ')}${L.length>6?'…':''}): las órdenes y sus horas se conservan, pero sin zona en el plano.`:'';},
  // al quitar o mover hojas, los recorridos dibujados siguen a su página
  async pages(id,mv){const L=recs('rut').filter(t=>t.planId===id&&t.pts?.length&&mv(t.page)!==t.page);if(L.length)await put(...L.map(t=>{const n=mv(t.page);return n?{...t,page:n}:{...t,pts:[],page:1};}));},
  // para las pruebas
  _t:{xlFilas,XT,pltAddT:(o,T)=>pltAdd(o,T),calC,calO,finOf,empL,setCal,fijaObras,ejesFit,medZonas,medPide,medCambia,mCam,complZ,zMenu,autoEst,EST,porPlano,matDlg,matOk,matE,matF,retr,lab0,reprog,copyFrom,copyZ,copyPick,zMisma,descruza,startEdit,zU,irTab,recs,get:id=>R.get(id),real,hPrev,qPrev,finOf,wdays,avisos,inscr,queda,hzDe,empDlg,empFilas,resum,ords,ordDlg,rutDlg,diaDlg,zsOf,SB,subL,subTot,exec,newOrd,newRut,parada,VW,PF,T,go,cfg,clip,SEL}};
})();
