import LeapsInBounds.Proofs.Z14129.CC
open CC
namespace C9
open Nat
set_option maxHeartbeats 0
set_option maxRecDepth 10000000
§pi:=0x1 †og " !!C#MF_l(Do$|c6]DfMN" †pr " !!S'eR_M,r}.Iyx+Cdjq%H/xlNk%7b2" †ol " !![bp''=ABiY&w>`pRt$Icfr'Ch>#A/5hV{qgfvC?B" †m6 " !!`%D}@Esnk#q}|SbOp=Q0TB7vXQ7%mzx~Eb+(u<g(_dE!Z=q}}" †o4 " !!b$grqcb4wS]gR2rf:qaoDTHdz058y(fF?e`,llWl,L>EVDXgD><Z@" †o0 " !!c#R9qRPP@.Je/4H>VNC`Rt[upZ%I.bY'eEN.CI+0|Q40!6<*-P" †po " !!c<evOg%ujAZ._H1/XbA.+4Hw[1,~%1>&CV1;eQ" †oh " !!c#n,{v&,#:~Yal$b/fznU&@r!" †v3 " !!c1&-8G>0JC@D+]6"
§fw(d:K) :K:=match d with |0=>pi |1=>og |2=>pr |3=>ol |4=>m6 |5=>o4 |6=>o0 |7=>po |8=>oh |9=>v3 |_=>0
†ah " !!c--{VLKKMrlS+" §p0:=ah/((1<<<1)+1) §p1:=ah/((1<<<2)+1) §p2:=ah/((1<<<4)+1) §p3:=ah/((1<<<8)+1) §p4:=ah/((1<<<16)+1) §p5:=ah/((1<<<32)+1) §p6:=ah/((1<<<64)+1) §p7:=ah/((1<<<128)+1) §p8:=ah/((1<<<256)+1) §co:=za ah (an (za ah p0) p1) §cp:=za ah (an (za ah p1) p2) §cq:=za ah (an (za ah p2) p3) §cr:=za ah (an (za ah p3) p4) §ct:=za ah (an (za ah p4) p5) §cu:=za ah (an (za ah p5) p6) §cv:=za ah (an (za ah p6) p7) §db:=za ah (an (za ah p7) p8) §r4:=m6
§cj(x:K) :LN:=km (an 0x1008040201008040201008040201 (ª x 8)) (km (an 0x1008040201008040201008040201 (ª x 7)) (km (an 0x1008040201008040201008040201 (ª x 6)) (km (an 0x1008040201008040201008040201 (ª x 5)) (km (an 0x1008040201008040201008040201 (ª x 4)) (km (an 0x1008040201008040201008040201 (ª x 3)) (km (an 0x1008040201008040201008040201 (ª x 2)) (km (an 0x1008040201008040201008040201 (ª x 1)) (km (an 0x1008040201008040201008040201 (ª x 0)) ([])))))))))
§bj(rank bv pk:K)(aw:L (LN)) :Q:=be ble bv rank§zf§!(ble (cc (cj (bs aw rank 0 1)) 0) pk)
def bi:K->K->K->K
 |0,_,x=>x
 |f+1,ay,x=>
  let bad:=an (an x (¥ ah (ª x 1))) ay
  be eq bad 0§x§bi f ay (za (za x bad) (¦ bad 1))
§bz(t r:K) :K:=bi 9 (an t 255) r
def bo:K->K->LN->LN->Q
 |0,_,_,_=>ze
 |n+1,r,x::v,old::ties=>!(blt x (bz old r)) && bo n r v ties
 |_,_,_,_=>ze
def bk(ax r:K) :LN->Q
 |[]=>ze
 |x::v=>
   let common:=an r x;let c1:=an common (¥ common 1);let c2:=an c1 (¥ c1 1);let c3:=an c2 (¥ c2 1)
   (eq c3 0 || ble (¨ (ae common) ax) 12) && bk ax r v
§bl(b:K) :K:=
 let q:=r4;let q:=be tb b 0§q§an q p0;let q:=be tb b 1§q§an q p1;let q:=be tb b 2§q§an q p2;let q:=be tb b 3§q§an q p3;let q:=be tb b 4§q§an q p4;let q:=be tb b 5§q§an q p5;let q:=be tb b 6§q§an q p6;let q:=be tb b 7§q§an q p7;let q:=be tb b 8§q§an q p8
 q
§kr(q0:K) :K:=
 let q:=q0;let q:=go q (¦ (an q p0) 1);let q:=go q (¦ (an q p1) 2);let q:=go q (¦ (an q p2) 4);let q:=go q (¦ (an q p3) 8);let q:=go q (¦ (an q p4) 16);let q:=go q (¦ (an q p5) 32);let q:=go q (¦ (an q p6) 64);let q:=go q (¦ (an q p7) 128);let q:=go q (¦ (an q p8) 256)
 q
§br(t acc:K) :K:=
 let q:=acc;let q:=be tb t 0§an q co§q;let q:=be tb t 1§an q cp§q;let q:=be tb t 2§an q cq§q;let q:=be tb t 3§an q cr§q;let q:=be tb t 4§an q ct§q;let q:=be tb t 5§an q cu§q;let q:=be tb t 6§an q cv§q;let q:=be tb t 7§an q db§q
 q
§bg(ap:LN)(r sh:K) :LN:=match ap with
 |[c0,c1,c2,c3,c4,c5,c6,c7,c8]=>[be tb r 0§go c0 sh§c0,be tb r 1§go c1 sh§c1,be tb r 2§go c2 sh§c2,be tb r 3§go c3 sh§c3,be tb r 4§go c4 sh§c4,be tb r 5§go c5 sh§c5,be tb r 6§go c6 sh§c6,be tb r 7§go c7 sh§c7,be tb r 8§go c8 sh§c8]
 |_=>ap
§ao(bb:K)(ap:LN) :K × K:=match ap with
 |[c0,c1,c2,c3,c4,c5,c6,c7,c8]=>
   let d0:=¥ bb (ae c0);let d1:=¥ bb (ae c1);let d2:=¥ bb (ae c2);let d3:=¥ bb (ae c3);let d4:=¥ bb (ae c4);let d5:=¥ bb (ae c5);let d6:=¥ bb (ae c6);let d7:=¥ bb (ae c7);let d8:=¥ bb (ae c8)
   (¸ d8 (¸ d7 (¸ d6 (¸ d5 (¸ d4 (¸ d3 (¸ d2 (¸ d1 (d0)))))))),d0+d1+d2+d3+d4+d5+d6+d7+d8)
 |_=>(0,0)
§cb(ap:LN) :K:=match ap with |[c0,c1,c2,c3,c4,c5,c6,c7,c8]=>® (ae c8) (® (ae c7) (® (ae c6) (® (ae c5) (® (ae c4) (® (ae c3) (® (ae c2) (® (ae c1) (ae c0)))))))) |_=>99
§ca(ap:LN) :K:=match ap with |[c0,c1,c2,c3,c4,c5,c6,c7,c8]=>¸ (ae c8) (¸ (ae c7) (¸ (ae c6) (¸ (ae c5) (¸ (ae c4) (¸ (ae c3) (¸ (ae c2) (¸ (ae c1) (ae c0)))))))) |_=>0
§bm(af nb ad size:K) :K:=° (ª af (nb-ad-size)) (¦ 1 size)
structure St where
 a:K
 b:K
 c:K
 d:Q
 e:K
 f:K
 g:K
 h:K
 j:LN
 k:K
 i:K
 l:LN
 m:LN
 n:LN
 t:K
 o:K
 p:K
 q:K
 r:K
 s:K
 u:K
 v:K
 w:K
 x:L (LN)
 y:K
 z:K
 A:K
 B:K
 C:K
 D:Q
 E:Q
mutual
def ar:K->St->K × Q × K
 |0,st=>(¦ 3 82,zf,st.y)
 |C+1,st=>match st.j with
  |[]=>be blt (cb st.n) st.c || (st.d && blt 10 (ca st.n))§(0,ze,st.y)§
   let r:=bw 5 st.h st.f st.g st.e st.n 0 0 0
   (¨ 1099511627776 (© r.1 0x1000000000000000),r.2,st.y)
  |d::ab=>be ble 7 st.i && (let dm:=ao st.c st.n
       blt (ln st.j) dm.1 || blt st.k dm.2)§(0,ze,st.y)§
   let D:=br st.t
    (an (an (fw d)
     (be eq st.o 511§ah§¥ (¦ 1 (st.o+1)) 1))
     (¥ ah st.r))
   let bu:=be eq d st.s§st.u+1§1;let bh:=be eq d st.s§© st.v bu§st.v;let ai:=be ble bh 1§0§¨ (log2 (¥ bh 1)) 1
   aa C D {st with z:=bu,A:=bh,B:=ai,C:=bn ab 0,D:=!mt ab,E:=(!mt ab && blt 12 (¨ d (bn ab 0)))}
def aa:K->K->St->K × Q × K
 |0,_,st=>(¦ 3 82,zf,st.y)
 |C+1,D,st=>be eq D 0§(0,ze,st.y)§match st.j with
  |[]=>(¦ 4 82,zf,st.y)
  |d::ab=>
   let rest:=an D (¥ D 1);let r:=log2 (za D rest)
   be !(bo (be eq d st.s§st.u§0) r st.l st.m) || (st.E && !(bk st.C r st.l))§aa C rest st
   §be ble st.b st.y§(¦ 2 82,zf,st.y)§
   let A:=be eq d st.s§(match st.x with |g::gs=>(r::g)::gs |[]=>[[r]])§[r]::st.x;let pk2:=¨ (¦ st.w 9) r
   be tb st.a (st.b-1-st.y)§be eq st.B 0 || blt st.b (st.y+1+st.B)§(¦ 5 82,zf,st.y)§
    let rank:=bm st.a st.b (st.y+1) st.B
    be !(bj rank st.A pk2 A)§(¦ 1 82,zf,st.y)§
    let E:=aa C rest {st with y:=st.y+1+st.B}
    (¨ E.1 1048577,E.2.1,E.2.2)
   §
    let q:=bl r;let B:=an st.p q;let up22:=be eq (an B (¥ ah st.q)) 0§st.r§go st.r (kr B);let bq:=ar C {st with j:=ab,k:=¥ st.k d,i:=st.i+1,l:=r::st.l,m:=st.t::st.m,n:=bg st.n r (¦ 1 (st.i+1)),t:=an st.t (¥ ah (za r (ª r 1))),o:=(be st.D && eq st.C d§r§511),p:=go st.p q,q:=go st.q B,r:=up22,s:=d,u:=st.z,v:=st.A,w:=pk2,x:=A,y:=st.y+1}
    be !bq.2.1§bq§
    let E:=aa C rest {st with y:=bq.2.2}
    (¨ (¨ bq.1 E.1) 1,E.2.1,E.2.2)
end
def ac:LN->St->St
 |[],st=>st
 |r::path,st=>
   let d:=ae r;let ab:=bp st.j [];let bu:=be eq d st.s§st.u+1§1;let bh:=be eq d st.s§© st.v bu§st.v;let q:=bl r;let B:=an st.p q;let up22:=be eq (an B (¥ ah st.q)) 0§st.r§go st.r (kr B);let A:=be eq d st.s§(match st.x with |g::gs=>(r::g)::gs |[]=>[[r]])§[r]::st.x
   ac path {st with j:=ab,k:=¥ st.k d,i:=st.i+1,l:=r::st.l,m:=st.t::st.m,n:=bg st.n r (¦ 1 (st.i+1)),t:=an st.t (¥ ah (za r (ª r 1))),o:=(be !mt ab && eq (bn ab 0) d§r§511),p:=go st.p q,q:=go st.q B,r:=up22,s:=d,u:=bu,v:=bh,w:=¨ (¦ st.w 9) r,x:=A}
§ba(af nb:K)(profile:LN)(bb:K)(ci:Q) (av bt cd bx:K) (path:LN) (ad:K) :
  K × Q × K:=ar 1000000 {ac path {a:=af,b:=nb,c:=bb,d:=ci,e:=av,f:=bt,g:=cd,h:=bx,j:=profile,k:=profile.sum,i:=0,l:=[],m:=[],n:=[1,1,1,1,1,1,1,1,1],t:=255,o:=511,p:=0,q:=0,r:=0,s:=99,u:=0,v:=1,w:=0,x:=[],y:=0,z:=0,A:=1,B:=0,C:=0,D:=zf,E:=zf} with y:=ad}
end C9