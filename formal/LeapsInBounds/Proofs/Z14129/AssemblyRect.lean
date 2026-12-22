import LeapsInBounds.Proofs.Z14129.AssemblyTables open Nat List def jv (f:Nat->Nat):LN->Nat|[]=>0|x::i=>f x+jv f i
@wo (f:Nat->Nat) (i ys:LN):jv f (i++ys)=jv f i+jv f ys:=by iu i with|nil=>![jv]|cons x i o=>![jv,o];~
@sqR {f g:Nat->Nat} (h:∀x,f x≤g x):∀i:LN,jv f i≤jv g i|[]=>³ 0|x::i=>add_le_add (h x) (sqR h i)
@ns {f g:Nat->Nat}:∀i:LN,(∀x∈i,f x≤g x)->jv f i≤jv g i
 |[],_=>³ 0 |x::i,h=>add_le_add (h x (by !)) (ns i (λy hy=>h y (by ![hy])))
@np(c:K):∀i:LN,jv (λ_=>c) i=ln i*c
 |[]=>by ![jv]
 |_::i=>by:c+jv (λ_=>c) i=(ln i+1)*c;rw[np c i,»,¡];~
@no(f g:K->K):∀i:LN,jv (λx=>f x+g x) i=jv f i+jv g i
 |[]=>rfl
 |x::i=>by:f x+g x+jv (λx=>f x+g x) i=(f x+jv f i)+(g x+jv g i);rw[no f g i];~
@oe(c:K) (f:K->K):∀i:LN,jv (λx=>c*f x) i=c*jv f i
 |[]=>by ![jv]
 |x::i=>by:c*f x+jv (λx=>c*f x) i=c*(f x+jv f i);rw[oe c f i,¿] def ck (f:K × K->K):L (K × K)->K|[]=>0|r::l=>f r+ck f l
@ot(c:K) (f:K × K->K):∀l:L (K × K),ck (λr=>c*f r) l=c*ck f l
 |[]=>by ![ck]
 |r::l=>by:c*f r+ck (λr=>c*f r) l=c*(f r+ck f l);rw[ot c f l,¿]
@rc{f g:K × K->K}:∀l:L (K × K),l≠[]->(∀r∈l,f r<g r)->ck f l<ck g l
 |[],hne,_=>ab rfl hne
 |[r],_,h=>by $:=h r (by !);:f r+0<g r+0;~
 |r::r'::l,_,h=>by $h1:=h r (by !);$h2:=rc (r'::l) (by !) (λs hs=>h s (by ![hs]));:f r+ck f (r'::l)<g r+ck g (r'::l);~
inductive l8:LN->Prop where
 |nil:l8 [] |single (a:K):l8 [a] |cons {a b:K} {B:LN} (h:b<=a) (t:l8 (b::B)):l8 (a::b::B)
@l8.tail {a:K} {ds:LN} (h:l8 (a::ds)):l8 ds:=by
 cs ds with
 |nil=>\l8.nil
 |cons b B=>
   cs h with|cons _ t=>\t
@l8.head_le {a:K} {ds:LN} (h:l8 (a::ds)):∀x∈ds,x<=a:=by
 iu ds generalizing a with
 |nil=>,x n;!at n
 |cons b B o=>
   ,x n;cs h with
   |cons hab t=>
     so[zs]at n;rc n with rfl|n
     · \hab
     · $:=o t x n;~
@q7(a:K):∀ds:LN,(∀x∈ds,x<=a)->jx ds<=ln ds*a
 |[],_=>by ![jx]
 |x::i,h=>by $n:x<=a:=h x (by !);$o:=q7 a i (λy hy=>h y (by ![hy]));:x+jx i<=(ln i+1)*a;rw[»,¡];~
@vj(i ys:LN):jx (i++ys)=jx i+jx ys:=by iu i with|nil=>![jx]|cons x i o=>![jx,o];~
def c4:K->K|0=>0|1=>0|2=>0|3=>0|4=>1|5=>5|6=>15|7=>35|8=>70|9=>126|_=>0
@vm(d:K)(hd:d<=8):15+20*d<=c4 d+120:=by
 $b6:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6\/d=7\/d=8:=by~
 rc b6 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>dc
@mq:∀ds:LN,jv (λd=>d) ds=jx ds
 |[]=>rfl
 |x::i=>by:x+jv (λd=>d) i=x+jx i;rw[mq i]
@si(ds:LN) (bc:ln ds=14) (lK:∀d∈ds,d<=8) (hinc:jv c4 ds<=210):jx ds<=84:=by $hsum:=ns ds (f:=λd=>15+20*d) (g:=λd=>c4 d+120) (λd hd=>vm d (lK d hd));rw[no,np,oe,no,np,bc]at hsum;rw[mq]at hsum;~
§U (E:K->K->Prop) (m b:K):Prop:=∀w,E m w->w<=b
@m1{E:K->K->Prop}{m b:K} (b0:∀w w',w'<=w->E m w->E m w') (b5:¬E m (b+1)):U E m b:=by
 ,w hw;bq h:w<=b
 · \h
 · \ab (b0 w (b+1) Ω hw) b5
