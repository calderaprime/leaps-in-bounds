import LeapsInBounds.Proofs.Z14129.MacroMod
import LeapsInBounds.Proofs.Z14129.AssemblyWalk
open Nat List
pairReg ps oj
@kg{b:Q}(h:b≠ze):b=zf:=by cs b with|false=>rfl|true=>\ab ρ h
pair pf @pb(g e d:K)(j:LN)(a:S9)(o:e≠0)(m:a.j=d::j)(f:(B9 (g+1) e a).2.1=ze):kj d e a=ze&(B9 g (kc e) a).2.1=ze\/kj d e a=zf&ble a.b a.y=zf&(tb a.a (a.b-1-a.y)=ze&(B9 g (kc e) {a with y:=a.y+1+a.B}).2.1=ze\/tb a.a (a.b-1-a.y)=zf&∃A,a.y+1<=A&(B9 g (kc e) {a with y:=A}).2.1=ze):=by
 bq n:kj d e a=ze
 · left;rf⟨n,?_⟩;rw[r7 g e d j a o m n]at f;\f
 · right;$k:=kg n;bq hn:ble a.b a.y=ze
   · rw[qi g e d j a o m k hn]at f;!at f
   · $B:=kg hn;rf⟨k,B,?_⟩;bq l:tb a.a (a.b-1-a.y)=ze
     · left;rf⟨l,?_⟩;bq hw:(eq a.B 0||blt a.b (a.y+1+a.B))=ze
       · rw[ra g e d j a o m k B l hw]at f;!at f
       · $hw2:=kg hw;bq hbt:(!(J9 (M9 a.a a.b (a.y+1) a.B) a.A (l7 e a) (l9 d e a)))=ze
         · rw[sa g e d j a o m k B l hw2 hbt]at f;!at f
         · rw[py g e d j a o m k B l hw2 (kg hbt)]at f;qz f
     · right;$hsb2:=kg l;rf⟨hsb2,?_⟩;rw[q2 g e d j a o m k B hsb2]at f;zz at f;.⟨bq,lV⟩:∃c:K×Q×K,c=E9 g {a with j:=j,k:=¥ a.k d,i:=a.i+1,l:=ju e::a.l,m:=a.t::a.m,n:=G9 a.n (ju e) (¦ 1 (a.i+1)),t:=an a.t (¥ H9 (za (ju e) (ª (ju e) 1))),o:=be a.D&&eq a.C d§ju e§511,p:=go a.p (D9 (ju e)),q:=go a.q (an a.p (D9 (ju e))),r:=be eq (an (an a.p (D9 (ju e))) (¥ H9 a.q)) 0§a.r§go a.r (R9 (an a.p (D9 (ju e)))),s:=d,u:=a.z,v:=a.A,w:=l7 e a,x:=l9 d e a,y:=a.y+1}:=⟨_,ρ⟩;rw[<-lV]at f;bq hch:bq.2.1=ze
       · $hpos:a.y+1<=bq.2.2:=by rw[lV];rf nlt ?_ ((ps g).1 _);\³ _
         rw[hch]at f;\⟨bq.2.2,hpos,by qz f⟩
       · $hch2:=kg hch;rw[hch2]at f;so[Bool.not_false,±]at f;rw[hch2]at f;\ab f Δ
pair rr @rm(g d:K)(j:LN)(a:S9)(m:a.j=d::j)(f:(E9 (g+1) a).2.1=ze):(ble 7 a.i&&(let dm:=O9 a.c a.n;blt (ln a.j) dm.1||blt a.k dm.2))=ze\/(B9 g (C9.br a.t (an (an (C9.fw d) (be eq a.o 511§H9§¥ (¦ 1 (a.o+1)) 1)) (¥ H9 a.r)))
 {a with z:=(be eq d a.s§a.u+1§1),A:=(be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v),B:=(be ble (be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v) 1§0§¨ (Nat.log2 (¥ (be eq d a.s§© a.v (be eq d a.s§a.u+1§1)§a.v) 1)) 1),C:=bn j 0,D:=!mt j,E:=(!mt j&&blt 12 (¨ d (bn j 0)))}).2.1=ze:=by
 bq n:(ble 7 a.i&&(let dm:=O9 a.c a.n;blt (ln a.j) dm.1||blt a.k dm.2))=ze
 · left;\n
 · right;rw[tg g d j a m (kg n)]at f;\f
pair xo @x9(g:K)(a:S9)(m:a.j=[])(f:(E9 (g+1) a).2.1=ze):(blt (C9.cb a.n) a.c||(a.d&&blt 10 (C9.ca a.n)))=ze\/(CC.bw K5 a.h a.f a.g a.e a.n 0 0 0).2=ze:=by
 bq n:(blt (C9.cb a.n) a.c||(a.d&&blt 10 (C9.ca a.n)))=ze
 · left;\n
 · right;rw[tn g a m (kg n)]at f;qz f
example : @pf = @pf := rfl
#print axioms pf
#print axioms rr
#print axioms xo
