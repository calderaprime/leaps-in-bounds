import LeapsInBounds.Proofs.Z14129.MacroMod
import LeapsInBounds.Proofs.Z14129.AssemblyInv
open Nat List CC
§xF(n c:K)(ci:Q)(prof:LN)(m u v t x:K)(R:LN):Prop:= ln R=ln prof&(∀w∈R,w<2^n)&ma R=prof&(∀j,j<n->c-1<=xC R j)&(ci=zf∨∀j,j<n->xC R j<=9)&xP n R&xHd m u v t x (xCl n R)
@xFcol{n c:K}{ci:Q}{prof:LN}{m u v t x:K}{R js:LN} (h:xF n c ci prof m u v t x R)(hjs:js.Perm (lI n)) (hma:ma (R.map (xCf js))=prof):xF n c ci prof m u v t x (R.map (xCf js)):=by
 .⟨hln,hrow,-,hcol,hmax,hP,hd⟩:=h;$hjslen:ln js=n:=by $:=hjs.length_eq;![length_range]at this;\this
 rf⟨by ![hln],λw hw=>by
   rw[mem_map]at hw;.⟨r,-,rfl⟩:=hw;$:=fX js r;rw[hjslen] at this;\this,hma,λj hj=>gH n js R hjs (λk=>c-1<=k) hcol j hj,hmax.elim zc λhm=>zd λj hj=>gH n js R hjs (λk=>k<=9) hm j hj,hI n js R hjs hP,jK hjs hd⟩
@jMq{A B:LN}(h:A.Perm B)(hA:ln A<=13)(n:K):∃js:LN, js.Perm (lI 14)&gt js 13 0=0&(∀i,ln A<i->i<14->gt js (13-i) 0=i)& xCl n A=(xCl n B).map (xCf js):=by
 .⟨σ,hσ,mH⟩:=jL h;$hσlen:ln σ=ln A:=by $:=hσ.length_eq;![length_range]at this;\this
 $hσmem:∀i,i<ln A->gt σ i 0<ln A:=λi hi=>by
  $lU:gt σ i 0∈σ:=by rw[nF,getElem?_eq_getElem (by rw[hσlen];\hi)];!
  $:=hσ.mem_iff.mp lU;rw[mem_range] at this;\this
 $g:∀i,i<14->(if i=13 then 0 else if 13-i<=ln A then gt σ (12-i) 0+1 else 13-i)<14:=by
  ,i hi;bq h1:i=13
  · ![h1]
  · bq h2:13-i<=ln A
    · rw[mU h1,mV h2];$:=hσmem (12-i) Ω;~
    · rw[mU h1,mU h2];~
 rf⟨(lI 14).map λi=>if i=13 then 0 else if 13-i<=ln A then gt σ (12-i) 0+1 else 13-i,?_,?_,?_,?_⟩
 · ay jA _ _ g;,i hi j hj he;bq hi13:i=13
   · sb hi13;bq hj13:j=13
     · \hj13.symm
     · rw[mV rfl]at he;bq h2:13-j<=ln A
       · rw[mU hj13,mV h2]at he;~
       · rw[mU hj13,mU h2]at he;~
   · bq hj13:j=13
     · sb hj13;rw[mV rfl]at he;bq h2:13-i<=ln A
       · rw[mU hi13,mV h2]at he;~
       · rw[mU hi13,mU h2]at he;~
     · bq h2:13-i<=ln A
       · bq h3:13-j<=ln A
         · rw[mU hi13,mV h2,mU hj13,mV h3]at he;$hnd:σ.Nodup:=hσ.nodup_iff.mpr nodup_range;$:=(hnd.getD_inj (show 12-i<ln σ by rw[hσlen];~) (show 12-j<ln σ by rw[hσlen];~)).mp (by~:gt σ (12-i) 0=gt σ (12-j) 0);~
         · rw[mU hi13,mV h2,mU hj13,mU h3]at he;$:=hσmem (12-i) Ω;~
       · bq h3:13-j<=ln A
         · rw[mU hi13,mU h2,mU hj13,mV h3]at he;$:=hσmem (12-j) Ω;~
         · rw[mU hi13,mU h2,mU hj13,mU h3]at he;~
 · rw[jH _ _ 13 (by !)];!
 · ,i hi1 hi2;rw[jH _ _ (13-i) (by ![length_range];~)];$hr:(lI 14).getD (13-i) 0=13-i:=by rw[nF];![getElem?_range (by~:13-i<14)]
   rw[hr,mU (by~:¬13-i=13),mU (by~:¬13-(13-i)<=ln A)];~
 · ay iZ (by ![xCl]);,j hj;![xCl]at hj;$hcl:∀R:LN,(xCl n R).getD j 0=1|||xMk R j 0:=λR=>by
    :((lI n).map λj=>1|||xMk R j 0).getD j 0=_;rw[jH _ _ j (by ![hj])];$hr:(lI n).getD j 0=j:=by rw[nF];![getElem?_range hj]
    rw[hr]
   $hB:ln B=ln A:=by $:=h.length_eq;~
   rw[hcl A,jH _ _ j (by ![xCl,hj]),hcl B];ay eq_of_testBit_eq;,p;$hm:∀(R:LN)(q:K),tb (1|||xMk R j 0) q= if q=0 then ze else if q<=ln R then tb (R.getD (q-1) 0) j else zf:=λR q=>by
     rw[zi,jB];bq hq:q=0
     · sb hq;!
     · bq hq2:q<=ln R
       · ![hq,hq2,show 0<q by og,show tb 1 q=zf from zj (lH hq)]
       · ![hq,hq2,show tb 1 q=zf from zj (lH hq)]
   bq hp:p<14
   · $ejs:((lI 14).map λi=>if i=13 then 0 else if 13-i<=ln A then gt σ (12-i) 0+1 else 13-i).getD (14-1-p) 0=if p=0 then 0 else if p<=ln A then gt σ (p-1) 0+1 else p:=by
      rw[jH _ _ _ (by ![length_range];~)];$hr:(lI 14).getD (14-1-p) 0=14-1-p:=by rw[nF,getElem?_eq_getElem (show 14-1-p<ln (lI 14) by ![length_range];~)];!
      rw[hr];bq hp0:p=0
      · sb hp0;!
      · bq hpA:p<=ln A
        · ![show ¬(14-1-p=13) by og,show 13-(14-1-p)<=ln A by~,hp0,hpA,show 12-(14-1-p)=p-1 by og]
        · ![show ¬(14-1-p=13) by og,show ¬13-(14-1-p)<=ln A by~,hp0,hpA,show 13-(14-1-p)=p by og]
     rw[fY _ _ p (by ![length_map,length_range];~)];so[length_map,length_range];rw[ejs,show decide (((1|||xMk B j 0)>>>(if p=0 then 0 else if p<=ln A then gt σ (p-1) 0+1 else p))%2=1)= tb (1|||xMk B j 0) (if p=0 then 0 else if p<=ln A then gt σ (p-1) 0+1 else p) from by
       rw[mR,←mZ]]
     bq hp0:p=0
     · sb hp0;![hm]
     · bq hpA:p<=ln A
       · rw[mU hp0,mV hpA,hm A p,hm B (gt σ (p-1) 0+1),mU hp0, mV hpA,mU (show ¬gt σ (p-1) 0+1=0 by og), mV (show gt σ (p-1) 0+1<=ln B by rw[hB];$:=hσmem (p-1) Ω;~),show gt σ (p-1) 0+1-1=gt σ (p-1) 0 from Nat.add_sub_cancel _ _]
         ex congrArg (λr=>tb r j) (mH (p-1) Ω)
       · rw[mU hp0,mU hpA,hm A p,hm B p,mU hp0,mU hpA, mU (show ¬p<=ln B by rw[hB];~),mU hp0]
   · $hbA:1|||xMk A j 0<˚:=jC n A hA _ (by rw[xCl,mem_map];exact⟨j,mem_range˃hj,rfl⟩);$hbC:xCf ((lI 14).map λi=>if i=13 then 0 else if 13-i<=ln A then gt σ (12-i) 0+1 else 13-i) (1|||xMk B j 0)<˚:=by
      $:=fX ((lI 14).map λi=>if i=13 then 0 else if 13-i<=ln A then gt σ (12-i) 0+1 else 13-i) (1|||xMk B j 0);qz this
     rw[zj (kV hbA (¹ (by decide:(1:K)<=2) (by og:14<=p))), zj (kV hbC (¹ (by decide:(1:K)<=2) (by og:14<=p)))]
@xFrow{n c:K}{ci:Q}{prof:LN}{m u v t x:K}{A B:LN} (h:xF n c ci prof m u v t x B)(hperm:A.Perm B)(hma:ma A=prof) (hv:∀js:LN,js.Perm (lI 14)->gt js 13 0=0->(∀i,ln prof<i->i<14->gt js (13-i) 0=i)->∀y,y<16384->tb v y=ze->tb v (xCf js y)=ze)
 (hprof:ln prof<=13):xF n c ci prof m u v t x A:=by
 .⟨hln,hrow,-,hcol,hmax,hP,hd⟩:=h;$hlnA:ln A=ln prof:=by $:=hperm.length_eq;~
 rf⟨hlnA,λw hw=>hrow w (hperm.mem_iff.mp hw),hma,λj hj=>by
   $e:xC A j=xC B j:=by uf xC;ex (hperm.filter _).length_eq
   rw[e];\hcol j hj,hmax.elim zc λhm=>zd λj hj=>by
   $e:xC A j=xC B j:=by uf xC;ex (hperm.filter _).length_eq
   rw[e];\hm j hj,iB n hperm.symm hP,?_⟩
 .⟨js,hjs,hfix,hjsfix,he⟩:=jMq hperm (by rw[hlnA];\hprof) n;rw[he];ay iU hjs _ (hv js hjs hfix (λi hi1 hi2=>hjsfix i (by rw[hlnA];\hi1) hi2)) hd;ex jC n B (by $:=hperm.length_eq;rw[hlnA] at this;~)
pairReg eN eO
pairReg gE gF
pairReg gU gV
pairReg gL gM
pairReg kK kL
pairReg jS jT
pairReg i9 i8
pair case8 @case9{a b c:K}{ci:Q}{v t u x:K}{prof:LN} (hprof:∀p1 p2 l1 l2 l3,prof=l1++p1::l2++p2::l3->p2<=p1) (hprof13:ln prof<=13)(hne:prof≠[]) (hs:(C9.ba a b prof c ci v t u x [] 0).2.1=ze) (hv:∀js:LN,js.Perm (lI 14)->gt js 13 0=0->(∀i,ln prof<i->i<14->gt js (13-i) 0=i)->∀y,y<16384->tb v y=ze->tb v (xCf js y)=ze)
 (R0:LN)(h0:xF 9 c ci prof K5 u v t x R0):False:=by
 .⟨R,hR,hmax⟩:=gQ (xF 9 c ci prof K5 u v t x) xpk ⟨R0,h0⟩ ((2^K9)^13) λY hY=>by $hr:∀w∈Y,w<2^K9:=λw hw=>Nat.lt_of_lt_of_le (hY.2.1 w hw) (by decide);$:=fD Y hr;$hln:ln Y=ln prof:=hY.1;$h2:((2^K9):K)^ln Y<=(2^K9)^13:=¹ (by decide:(1:K)<=2^K9) (by rw[hln];\hprof13);exact Nat.le_trans (Nat.le_of_lt this) h2
 $hRf:=hR;.⟨hln,hrow,hma,hcol,hmaxci,hP,hd⟩:=hR;$hrow512:∀w∈R,w<512:=hrow;$hln13:ln R<=13:=by rw[hln];\hprof13
 ay eN a b c ci v t u x R 0
 · ,hR0;rw[hR0]at hma;!at hma;\hne hma
 · \hrow512
 · \gR R prof hma hprof
 · \hln13
 · \hcol
 · \hQ 9 (by decide) _ R hrow hmax λjs hjs=>xFcol hRf hjs (by rw[gE js R hjs hrow512,hma])
 · \hP
 · rw[hma];\hs
 · ay gU a b c ci v t u x _ R hrow512 hln13 hmax
   ,π r τ' hRs F hF kM hkM js hjs;$hG:=gL π (i9 a b c ci v t u x (ma R)) r F (ma τ') rfl hF;$hperm:(kM++τ').Perm R:=by ay Perm.trans ((gW _ kM (π++[r]) hkM hG.1).append_right τ');rw[hRs];![mS]
   $hmaY:ma (kM++τ')=prof:=by rw[mW,gI _ kM (π++[r]) hkM hG.1 hG.2,mW];:ma π++[ae r]++ma τ'=prof;rw[←hma,hRs];![mW]
   $hY:=xFrow hRf hperm hmaY hv hprof13;ex xFcol hY hjs (by rw[gE js _ hjs hY.2.1,hmaY])
 · ,q τ hq π r τ2 hπ;$hRsplit:R=π++r::(τ2++τ):=by rw[hq,hπ];![mS]
   co
   · ,l s hl hae;$hcl:∀l' s',π=l'++[s']->xF 9 c ci prof K5 u v t x (l'++[r,s']++(τ2++τ)):=by
      ,l' s' hl';$hs':s'=s:=by
       $e1:π.reverse=s::l.reverse:=by rw[hl];![reverse_append]
       $e2:π.reverse=s'::l'.reverse:=by rw[hl'];![reverse_append]
       rw[e2]at e1;!at e1;\e1.1
      $hae':ae r=ae s':=by rw[hs'];\hae
      $hperm:(l'++[r,s']++(τ2++τ)).Perm R:=by rw[hRsplit,hl',mS,mS];ex Perm.append_left l' (Perm.swap s' r (τ2++τ))
      $hmaY:ma (l'++[r,s']++(τ2++τ))=prof:=by rw[←iH hae',←hma,hRsplit,hl'];![mW]
      ex xFrow hRf hperm hmaY hv hprof13
     $hrows:∀w∈τ2++τ,w<2^K9:=by
      ,w hw;$hmem:w∈R:=by
       rw[hRsplit];rc mem_append.mp hw with hw|hw
       · ex mX _ (zq r (mY _ hw))
       · ex mX _ (zq r (mX _ hw))
      $:=hrow w hmem;og
     ex gT _ R hmax q τ π τ2 r hq hπ hcl hrows l s hl
   · ,p hp;$hcl2:∀Y js,Y.Perm R->ma Y=ma R->js.Perm (lI 9)->xF 9 c ci prof K5 u v t x (Y.map (xCf js)):=by ,Y js hYperm hYma hjs;$hY:=xFrow hRf hYperm (by rw[hYma,hma]) hv hprof13;ex xFcol hY hjs (by rw[gE js Y hjs hY.2.1,hYma,hma])
     ex kK _ R π τ2 τ r {i9 a b c ci v t u x (ma R) with y:=0} hRsplit hrow512 hmax hcl2 p hp
 · \hmaxci
 · \jS a b c ci v t u x R hd
@hvPow{lQ:K}:∀js:LN,js.Perm (lI 14)->gt js 13 0=0->(∀i,lQ<i->i<14->gt js (13-i) 0=i)->∀y,y<16384->tb ((1<<<(2^(lQ+1)))-1) y=ze-> tb ((1<<<(2^(lQ+1)))-1) (xCf js y)=ze:=by
 intro js hjs _ hfix y _ hy;$e:∀z,tb ((1<<<(2^(lQ+1)))-1) z=zw (z<2^(lQ+1)):=λz=>by rw[shiftLeft_eq,¡,zm]
 rw[e]at hy ⊢;$hy':y<2^(lQ+1):=by qz hy
 rw[zp];ay bL _ (lQ+1);,k hk;bq hk14:k<14
 · $hjslen:ln js=14:=by $:=hjs.length_eq;![length_range]at this;\this
   rw[fY js y k (by rw[hjslen];\hk14),hjslen,show decide ((y>>>gt js (14-1-k) 0)%2=1)=tb y (gt js (14-1-k) 0) from by rw[mR,←mZ],
    hfix k (by og) hk14]
   ex zj (kV hy' (¹ (by decide:(1:K)<=2) hk))
 · $hlen:ln js=14:=by $:=hjs.length_eq;![length_range]at this;\this
   ex zj (kV (by $:=fX js y;rw[hlen]at this;\this) (¹ (by decide:(1:K)<=2) (by og:14<=k)))
@hvAl:∀js:LN,js.Perm (lI 14)->gt js 13 0=0->(∀i,13<i->i<14->gt js (13-i) 0=i)->∀y,y<16384->tb al y=ze->tb al (xCf js y)=ze:=λjs hjs _ _=>iV hjs
@hvZ0{lQ:K}:∀js:LN,js.Perm (lI 14)->gt js 13 0=0->(∀i,lQ<i->i<14->gt js (13-i) 0=i)->∀y,y<16384->tb z0 y=ze->tb z0 (xCf js y)=ze:=λjs hjs hfix _=>iW hjs hfix
@hvAnd{lQ v w:K} (hv:∀js:LN,js.Perm (lI 14)->gt js 13 0=0->(∀i,lQ<i->i<14->gt js (13-i) 0=i)->∀y,y<16384->tb v y=ze->tb v (xCf js y)=ze)
 (hw:∀js:LN,js.Perm (lI 14)->gt js 13 0=0->(∀i,lQ<i->i<14->gt js (13-i) 0=i)->∀y,y<16384->tb w y=ze->tb w (xCf js y)=ze):∀js:LN,js.Perm (lI 14)->gt js 13 0=0->(∀i,lQ<i->i<14->gt js (13-i) 0=i)->∀y,y<16384->tb (an v w) y=ze->tb (an v w) (xCf js y)=ze:=by
 ,js hjs hfix hfix2 y hy h;rw[show an v w=v&&&w from rfl,zg,µ]at h ⊢;ex⟨hv js hjs hfix hfix2 y hy h.1,hw js hjs hfix hfix2 y hy h.2⟩
#print axioms case8
