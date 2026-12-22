import LeapsInBounds.Proofs.Z14129.MacroMod
import LeapsInBounds.Proofs.Z14129.FrontEnd
open Nat List CC
def uL : List (LN×K×K)->LN->K->Option K
 |[],_,_=>none |(p,ad,Y)::LL,l,y=>if rs p=l∧ad=y then some Y else uL LL l y
theorem uM {LL l y Y} (h:uL LL l y=some Y): ∃p ad,(p,ad,Y)∈LL∧l=rs p∧y=ad := by
 induction LL with
 |nil=>simp[uL] at h
 |cons e LL ih=>
  obtain⟨p,ad,Y'⟩:=e;so[uL]at h;by_cases hc:rs p=l∧ad=y
  · simp[hc] at h;subst h;exact⟨p,ad,by simp,hc.1.symm,hc.2.symm⟩
  · simp[hc] at h;obtain⟨p',ad',hm,hl,hy⟩:=ih h;exact⟨p',ad',by simp[hm],hl,hy⟩
pair v8 mutual
def v9 (LL:List (LN×K×K)): K->S9->Option K
 |0,_=>none |f+1,a=>match uL LL a.l a.y with
  |some Y=>some Y |none=>match a.j with
   |[]=>if (blt (C9.cb a.n) a.c||(a.d&&blt 10 (C9.ca a.n))) then some a.y else if (CC.bw K5 a.h a.f a.g a.e a.n 0 0 0).2 then some a.y else none
   |d::C=>if (ble 7 a.i&&(let dm:=O9 a.c a.n;blt (ln (d::C)) dm.1||blt a.k dm.2)) then some a.y
     else e9 LL f (C9.br a.t (an (an (C9.fw d) (be eq a.o 511§H9§¥ (¦ 1 (a.o+1)) 1)) (¥ H9 a.r))) {a with z:=(be eq d a.s§a.u+1§1),A:=(be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v),B:=(be ble (be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v) 1§0§¨ (log2 (¥ (be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v) 1)) 1),C:=bn C 0,D:=!mt C,E:=(!mt C&&blt 12 (¨ d (bn C 0)))}
def e9 (LL:List (LN×K×K)): K->K->S9->Option K
 |0,_,_=>none |f+1,D,a=>if eq D 0 then some a.y else match a.j with
  |[]=>none |d::C=>if kj d D a then e9 LL f (kc D) a else if ble a.b a.y then none else if tb a.a (a.b-1-a.y) then if (eq a.B 0||blt a.b (a.y+1+a.B)) then none else if !(J9 (M9 a.a a.b (a.y+1) a.B) a.A (l7 D a) (l9 d D a)) then none else e9 LL f (kc D) {a with y:=a.y+1+a.B}
   else match v9 LL f {a with j:=C,k:=¥ a.k d,i:=a.i+1,l:=ju D::a.l,m:=a.t::a.m,n:=G9 a.n (ju D) (¦ 1 (a.i+1)),t:=an a.t (¥ H9 (za (ju D) (ª (ju D) 1))),o:=be a.D&&eq a.C d§ju D§511,p:=go a.p (D9 (ju D)),q:=go a.q (an a.p (D9 (ju D))),r:=be eq (an (an a.p (D9 (ju D))) (¥ H9 a.q)) 0§a.r§go a.r (R9 (an a.p (D9 (ju D)))),s:=d,u:=a.z,v:=a.A,w:=l7 D a,x:=l9 d D a,y:=a.y+1} with
    |none=>none |some Y=>e9 LL f (kc D) {a with y:=Y}
end
pairReg e9 e8
pair b8 theorem b9 (e d:K)(C:LN)(a:S9)(hj:a.j=d::C) (hp:(ble 7 a.i&&(let dm:=O9 a.c a.n;blt (ln a.j) dm.1||blt a.k dm.2))=ze): E9 (e+1) a=(0,ze,a.y):=by rw[hj]at hp;so[C9.ar,hj,hp,±]
pair d8 theorem d9 {LL:List (LN×K×K)}{P:S9->Prop} (hcut:∀p ad Y,(p,ad,Y)∈LL->∀a,P a->a.l=rs p->a.y=ad->∀G,990000<=G->(E9 G a).2=(ze,Y)) (hy:∀a Y,P a->P {a with y:=Y}) (hz:∀a z A B C D E,P a->P {a with z:=z,A:=A,B:=B,C:=C,D:=D,E:=E}) (hchild:∀a d C D,a.j=d::C->P a->P {a with j:=C,k:=¥ a.k d,i:=a.i+1,l:=ju D::a.l,m:=a.t::a.m,n:=G9 a.n (ju D) (¦ 1 (a.i+1)),t:=an a.t (¥ H9 (za (ju D) (ª (ju D) 1))),o:=be a.D&&eq a.C d§ju D§511,p:=go a.p (D9 (ju D)),q:=go a.q (an a.p (D9 (ju D))),r:=be eq (an (an a.p (D9 (ju D))) (¥ H9 a.q)) 0§a.r§go a.r (R9 (an a.p (D9 (ju D)))),s:=d,u:=a.z,v:=a.A,w:=l7 D a,x:=l9 d D a,y:=a.y+1}):∀f,(∀a Y,P a->v9 LL f a=some Y->(E9 (990000+f) a).2=(ze,Y))∧(∀D a Y,P a->e9 LL f D a=some Y->(B9 (990000+f) D a).2=(ze,Y)):=by
 intro f;induction f with
 |zero=>
  constructor
  · intro a Y _ h;simp[v9] at h
  · intro D a Y _ h;simp[e9] at h
 |succ f ih=>
  obtain⟨ihAr,ihAa⟩:=ih;constructor
  · intro a Y hP h;rw[show 990000+(f+1)=(990000+f)+1 from by omega];cases hlu:uL LL a.l a.y with
    |some Y'=>
     so[v9,hlu]at h;injection h with h;subst h;obtain⟨p,ad,hm,hl,hy'⟩:=uM hlu;exact hcut p ad Y' hm a hP hl hy' _ (by omega)
    |none=>
     cases hj:a.j with
     |nil=>
      so[v9,hlu,hj]at h;cases hc:(blt (C9.cb a.n) a.c||(a.d&&blt 10 (C9.ca a.n))) with
      |true=>
       simp[hc] at h;subst h;rw[yf (990000+f) a hj hc]
      |false=>
       cases hb:(CC.bw K5 a.h a.f a.g a.e a.n 0 0 0).2 with
       |true=>
        simp[hc,hb] at h;subst h;rw[tn (990000+f) a hj hc];simp[hb]
       |false=>simp[hc,hb] at h
     |cons d C=>
      so[v9,hlu,hj]at h;cases hp:(ble 7 a.i&&((ln (d::C)).blt (O9 a.c a.n).1||a.k.blt (O9 a.c a.n).2)) with
      |true=>
       so[hp]at h;injection h with h;subst h;rw[b9 (990000+f) d C a hj (by rw[hj];\hp)]
      |false=>
       so[hp]at h;rw[←hj]at h;rw[tg (990000+f) d C a hj (by rw[hj];\hp)];exact ihAa _ _ Y (hz a _ _ _ _ _ _ hP) h
  · intro D a Y hP h;rw[show 990000+(f+1)=(990000+f)+1 from by omega];cases hD:eq D 0 with
    |true=>
     have hD0:D=0:=by simpa using hD
     so[e9,hD]at h;simp at h;subst h;subst hD0;rw[wl (990000+f) a]
    |false=>
     have hD0:D≠0:=by intro hh;rw[hh]at hD;simp at hD
     cases hj:a.j with
     |nil=>so[e9,hD,hj]at h;simp at h
     |cons d C=>
      so[e9,hD,hj]at h;cases hkj:kj d D a with
      |true=>
       simp[hkj] at h;rw[r7 (990000+f) D d C a hD0 hj hkj];exact ihAa _ a Y hP h
      |false=>
       cases hn:ble a.b a.y with
       |true=>simp[hkj,hn] at h
       |false=>
        cases htb:tb a.a (a.b-1-a.y) with
        |true=>
         cases hw:(eq a.B 0||blt a.b (a.y+1+a.B)) with
         |true=>simp[hkj,hn,htb,hw] at h
         |false=>
          cases hbt:(!(J9 (M9 a.a a.b (a.y+1) a.B) a.A (l7 D a) (l9 d D a))) with
          |true=>simp[hkj,hn,htb,hw,hbt] at h
          |false=>
           simp[hkj,hn,htb,hw,hbt] at h;rw[←hj]at h;rw[py (990000+f) D d C a hD0 hj hkj hn htb hw hbt];exact ihAa _ _ Y (hy a _ hP) h
        |false=>
         so[hkj,hn,htb,Bool.false_eq_true,if_false]at h;cases hch:v9 LL f ({a with j:=C,k:=¥ a.k d,i:=a.i+1,l:=ju D::a.l,m:=a.t::a.m,n:=G9 a.n (ju D) (¦ 1 (a.i+1)),t:=an a.t (¥ H9 (za (ju D) (ª (ju D) 1))),o:=be a.D&&eq a.C d§ju D§511,p:=go a.p (D9 (ju D)),q:=go a.q (an a.p (D9 (ju D))),r:=be eq (an (an a.p (D9 (ju D))) (¥ H9 a.q)) 0§a.r§go a.r (R9 (an a.p (D9 (ju D)))),s:=d,u:=a.z,v:=a.A,w:=l7 D a,x:=l9 d D a,y:=a.y+1}:S9) with
         |none=>so[hch]at h;\absurd h (by simp)
         |some Y'=>
          so[hch]at h;have hbq:=ihAr _ Y' (hchild a d C D hj hP) hch;rw[q2 (990000+f) D d C a hD0 hj hkj hn htb];zz;rw[hbq];rw[←hj]at h;exact ihAa _ _ Y (hy a _ hP) h
