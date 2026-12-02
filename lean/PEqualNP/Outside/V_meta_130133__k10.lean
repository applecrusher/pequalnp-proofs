import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130133__k10


lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''


def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 36 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 24 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def rows_I : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 24, 24, 24, 24, 24, 24, 24, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 44, 44, 44, 44, 44, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48, 48, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 52, 52, 52, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 58, 58, 58, 59, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 62, 62, 63, 63, 63, 63, 63, 63, 63, 4, 5, 6, 16, 17, 18, 20, 4, 5, 7, 11, 13, 16, 17, 19, 21, 25, 37, 49, 4, 6, 7, 11, 16, 18, 19, 22, 5, 6, 7, 11, 17, 18, 19, 23, 43, 4, 11, 13, 16, 25, 5, 11, 13, 17, 25, 29, 43, 45, 57, 6, 11, 18, 43, 4, 5, 6, 13, 20, 29, 45, 4, 6, 7, 11, 13, 22, 5, 6, 7, 11, 13, 23, 29, 43, 45, 16, 17, 18, 20, 25, 29, 57, 11, 16, 18, 19, 22, 25, 11, 17, 18, 19, 23, 25, 29, 43, 57, 4, 13, 16, 20, 21, 22, 25, 29, 61, 6, 18, 20, 22, 23, 29, 7, 11, 13, 19, 21, 22, 23, 25, 29, 61, 4, 16, 37, 49, 5, 17, 37, 43, 45, 49, 53, 57, 6, 18, 43, 7, 11, 19, 37, 43, 49, 4, 5, 6, 20, 37, 45, 53, 4, 6, 7, 22, 37, 5, 6, 7, 23, 37, 43, 45, 53, 43, 45, 57, 11, 13, 25, 37, 43, 45, 49, 57, 61, 11, 43, 4, 13, 37, 45, 61, 6, 43, 45, 7, 11, 13, 37, 43, 45, 61, 16, 17, 18, 20, 49, 53, 57, 16, 18, 19, 22, 49, 17, 18, 19, 23, 43, 49, 53, 57, 4, 16, 20, 21, 22, 37, 49, 53, 61, 6, 18, 20, 22, 23, 53, 7, 19, 21, 22, 23, 37, 49, 53, 61, 16, 25, 49, 57, 61, 18, 43, 57, 11, 19, 25, 43, 49, 57, 61, 20, 29, 45, 53, 57, 61, 22, 61, 23, 29, 43, 45, 53, 57, 61]
def xs_I : List ℕ := [0x3fdf7fdefbe1e8fda72ffbdffffed397f3ff3dfc3a5fba797f5cd55ffb77533f7897f00fe01ff0001fe001fc00ff8ff000fc7f87fe0003fe000ff80003fe0ff807ff80, 0x2a00b600db6101e70426c1844973822fc2006b6c409d7422bae09e4217bbb823127fc0ffc1fffc01fff01ff83000fff80ff8007fff803fff80fffe03c000ffff80000, 0x2df7c010defbbd48428db7e4a96ffff92555775f776504145df7fe2a52a1e1d45e3ffff0001fffffe00001fffc000fffff000007fffffc00000fffffc0000000000000, 0x375b6dda80010090040edb5edfb0010252603868385e18787618d15f6b4202086007ffffffe00000000001fffffff00000000007fffffffffffffffffffff000000000, 0x39fdf6bfef7ddeeffff80207124422448b8abf8fbf97efbf982060938c3c3c2f83c7fffffffffffffffffe000000000000000007fffffffffff0000000000000000000, 0x3e5e78dcf041e0f0870f1b97e3f8438713f32000201800206000811c004000300007fffffffffffffffffffffffffffffffffff8000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x5
  | 4 => 0x72
  | 5 => 0x3b0
  | 6 => 0x78e
  | 7 => 0x407
  | 8 => 0x36
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0xf5dbf82aedd0f75daac8490b722d6e065128b03e
  | 4 => 0xffba1c92ff9e77acff99c5f5ff6ffb21fe883a51fd6d0fb7fbe19afef9439b36f8e58a04f7bf1f5bf6cbac8af4cccb70f4690c63f430bf38f35a3283f10d25a8ee5748a1ec799203e8dc86b0e8738782e86ce161e4aa09cddd5b6b38d9819b32d88b0d4ad560f244d3784ca2d1b8e0fbcb961153cb4af4c0c950a982c836a66ac71f418dc67a5f8fc5e87623c4d805bbc30e8aa1c04aaeffbe5df10abb0e7517babf577eba98e785b7fa7155b27c7900b190122daf96671eab9f5147a6bc4900a315acc1a29f913da0e1d7049eb06f0f96c776d392b019bb925085008fc924848e10d4af8dcbb02e8b45d6c486abb88079fa70d079a5d2ae77b7ef0a75805efa68911d70675f742c67294eda6490f7076079a8a95e2c9bce5ceb48865c6e673d5c3133615bac39c25a09ecbe55fbfcd6558c5787556fce7a52c42ffe5058e87d4d1937ab478146a646e21d96455b65d74237bde541cd05b4380ad62b36de28e8364e29aa35bdc9503441b9932e4328dd2d1d85092c8187ca27decda426f223ab2519e77b24b7de0724a516d024506d812405ec8d236629dd1f325f4b17be0d781758c806141f7bd113f11d3513a939670fa19ef30f3b1a740e080a8f0c1327ac0656e3390199c2bc
  | 5 => 0xfffa9365ff6ffb21fef2347bfdcd2fbbfd8fbca3fd2c04cdfd2730a3fd1767c5fcba2c3afcb17695fca79de5fc6d1ad9fc236635fc205102fc101f7efbbcbffffbbb0b90fba0c299fb914589fb6dfb68fab88838fab1b322fa56851ffa37bf4cf99000fcf93f4f76f910b414f8a9153ff881bf5bf85360bff805aad7f7e68a29f7df9b45f7ce5777f74ec5eff742f421f71b3751f604b339f5c2004af5ab221cf57d43ddf57bedb7f548bd52f51bb096f4bdcd4af4a03eeff484df4cf403e27df3b6e352f399b006f387bda0f368e61af341d1a6f2f420e4f2ca6295f2c18d0ff25c4634f25336fcf20b1376f1afba6ef173ebcdf16d45acf1437c12f0edfe53f0c05cb2f07ca00ff05c4972f0518c86f046fd84f02c7b19f019f0dbefea04a8ef968adceec62bf4eea2afdaee92483fee5748a1ee438911ecebee2decc7d221ecbc126fec573fc4ec3d8ea4ebd5b8b5eb6e6d68eb32b7a7eaea36f6eae2de81ead72a86eabbc8adeaa7f572ea6b2acaea02260ee9f318b3e8f691a1e8c84f4de8932fe7e881a2d8e8691515e84054e0e7f80194e7928624e6bf3fa1e6bb7957e63452a6e61fe4bbe5fc0646e5b1d41fe52b8fe0e4faf06ae4d3197ee4c7674ee42174bde41cb600e41c6021e408751fe400a48fe3fc0984e3e71375e3d23eb0e3bcf613e3916db8e38a1a99e3652623e288b89fe281ff7de2244dace1bcabd4e18b7195e17adbb4e167fc65e13b0459e123680be117b5dbe0aec652e067e812e0509788e02e400bdfdd05afdfa25570df7de33ddf422711dec67d68dea56bc8de53dcf0de4e8b23de402656de17bf08dce6d743dca0e615dc234e93dc2162eadbef1d7bdb40e486db06da21daff966edad87b85dabf354bda057b7bd9fd6dc4d98a21e0d945e43bd9231b30d8e1b49ed8cb4ff2d88a79e3d858e742d7bc7612d75d0c04d69c0be3d688fd43d64b4f7fd5bd5796d5b7d179d56b5d37d4db1a4ad4b85e25d3fe9580d3f0ad79d3a14d00d355ec13d3303652d326336ad21029a4d1e7b2a1d19df1fcd11a2e2cd0d07cf8d0c83698d08f71e9d040fc06cfea1bebcfc735afcfaf0143cf2860b4cef7daf2cee54086cec86346ce965e78ce7cb1a8ce5d1e86ccacde18cc1a42b1cc0eeeeccbb8e04ccac16828ca8e2bafc982ee37c950a982c8f8102ac881210cc81ad85fc765cc30c76513a8c71f418dc6a17ae7c681244ac6575976c4743354c40ed962c3cebc26c3994bd0c397350ec36aa7dbc3501db9c2f16275c2889a80c27b6478c2178acfc1e6766ac1de1cd0c1238fb7c0fad5a0c0f525f7c0bffa80c04c9e2abfed341cbf9a6206bee7d0e6beca9d9abea67db0be139ea1bdcb3071bdc38881bdc16f8fbd6b4262bd66c5d4bd104717bd05b614bce046f2bca59071bc80d591bc7ad0cdbc5894d0bc4702bcbc40070dbc164d07bb7cdd4bbb506ab8bb281044bac0d59fbabf577eba4190d8b98ca04fb8f929e7b8ea251eb8d5150cb8d1241eb8c0eca4b896cb69b871e486b8523b02b7f35befb7f1a46bb7e1c50ab7df79d7b7c93747b77475bab76e7c38b7581cbab752f226b6c97a25b6697889b6454275b61b248ab59c185eb54d8969b53ea6f6b4b4d1bbb4a7b90ab48a307bb485022db4601071b44c516fb402094ab3ccab7cb3bc64bfb3b2906cb384ff21b35038fbb3455b93b2f632afb2cc37b9b236f37bb220eda8b17b4477b0e14734b087f822b030e944b02d7448b024c8feb007a525b0040712aff854e2af66f164af31a370af1f93ccae743dc2ae298583ae24649cae19f3b1acf3e33fac98e9f9ac70c2f8ac645942ac601565abfacff3abd4f275ababa5cfab81dafbab81851cab694d38ab55586bab38fc6aaa1a84f6aa174c67a9f8513aa96274a1a90a345aa8c183bea8932522a79bf609a76b7a49a7422aaaa725785da7251512a7077a6ba648b85da62c29e4a6015640a5b901eba4bc61cfa44bfc3ea443a6e0a3d0ff35a3ab7033a34a0dcea2e2fe0fa2d1b8f0a25295aaa2367b14a21d9081a1ed69caa1ddb760a1b154cba1770820a0eaa79ba0de7457a07aec3da06c044d9fef677a9fa0b4709f219b0d9eda22899e1ef7729e19a6299d81fb619d7116869d227c919cdfd74b9c67a4919c4850999c24696d9bdfd3479bc7d9189b603bc29b50936c9b4b35b79b3795089b2d1dcb9ade6aed9aaff7fd9aae6f569a76f4a299f396fe99e034ab9996f90d994d77a6991f439f98e49a6898a03f50988d32e098865379987fc3649856394097bc6f25972b8f8896bc250c9653fcd8963bcaa9962d8841960bddb1960b5d6b95f255bc957eb32b94a17499945c2484943bcde79436bdf3941b0a8e9412031393bc1afc9393dd0d934bc5f3931e05479296b9c4927d6fa89128be9390ff817b90f9ed3e909cab2e905b5cef903807d79007ba828fdc21468fdacfd88fb53d2a8faf04948f1e04bf8ef0a95d8ec822a28ea648d38e8998708e4e85478e28154e8e069fe28dfaa60b8d370efe8cdfbe0b8cddc6158c78b63d8c61274d8c1fd9558b899f1e8b7e02928b4d92418b473e2c8ab542b489b03b1989a164a089446bc4894341cb890b145588753da587fc3a7587bea1ca87b5f68087b1c32587898264876da0f98745380786c008d88622393d860ba6c985b5921e84f8fdf284f221fd845d2ed78445076a83ac9c48835cd870833b70038312b29e82ce7f9a82b8b2398272c94c827157aa8225fa9a8225ea9481b42fea81a6b5d38154547080b8535580797a68801952367fd8a69e7f56c9667f1e18837f101b7e7edb1b837ed3582c7e6c6e8c7e4db8ca7e3d6b987e0becf97dce9d847d54b1a07d4a2f6d7d3b36597d175d2f7cbefddf7c0d65287bdd29c07b61d6d87b5e61dc7b2443387a956b757a6291047a35a1ca79aafea479555230793e8f3778ddf15678dcac1c7897e29a7877708277fdd2517780d1757759b0a37735dcc876b2c88f761aef77760a7bc175fb4d3175c7371674fba1df74b3eb0e74b3aa13749dcb15748515c3742c4dfa73c97e3d7393b7b573765cce7359069a7304ca73729c67dd7273183e71f508ea713009877125018f703b1e1a6f7f5f426f01ecc96eff31f86e25b4746daddd586d4897e66d09e8676cb608646bd700166b5ab69f6b2ff6786aaf32c96a5da5a76a36ddeb6a0f4bb16a01dc1669fd0b1669f947f569e0ed1569c7140b69b8b4d7698a3e786942dc5b683a52eb682cc46667d12948679cf45a679c7a0e670e04ec665ae8ed663f47846638b3e865ebacd165bd4e356597cd6465916ed36517484b64675d106442c92563e531b963d5d18a62ddd931629cba03626701da62438fe861bff00b61a5de02616dcff360c917d660b29ca16079a8a960381945603599e55f9d617c5f65eb4b5f42f0a75f2583765efacc905e8cbbd25e2c9bce5df0f9d85de37ca25da1f2075d7102ac5d100a935cd8ae5c5cd675195c84ab005c50bb055c043b3c5bda6cf65bcd98c25bc494495bc1497f5b1b0c0a5aeb9e345add75de5a1a619c59c63b2959b7281c593aab945937e3555929e195588de38e5809c5d257cd54c1579214e15789929c578302b257101ce0569f77b25653804155ce991a55a9ec77558c5787558995da55813e4f555fcb0654f833045444e30653d5afd65345d79c52fcd8ad526bc85352064c56513c2c265127eb4551239e635106899b50a990bf50849c494ff0d0f64f6de8364f615f704f43125c4edd68304e7a3c0a4e42429b4daeef404dab3d914d875e384d64d88a4cdf663d4c86f7434c0023e04bfee3af4b78fe2c4b5aabbf4acd69ff4a58dc4849a82457498eed13495806c1494a026848033ff2469cee9e46321a1f45b2ddc54561b88d44fa922a44f975d944dbec3844ce91bb447c822a445ebe84442422da44220813438c702c43682d984358f60d430dfe2742896833427e16ef41fa907041d4854241c80b6d411b6bfa4110239f410a1edb4104ee7b40f2e71540e8050140d597eb40d409dd3fde8d333fceb8a93f6256ca3efa6bd13e0039853dcafb5a3d85c1de3d6da94d3d60722c3cc3e6b73c82a9fd3c62f07f3c4a59353c1babc13beba35b3ac6aeac3a41f93f3a2de7853a0bfd363921bba138e6377d38d6789038998bca3885c93b3880f90e386d94f73843ca233768ef17375b97fa372c861d36fdc2bf361de954360a928535c20bad3502302e34cdf3a934bb2c0c34b094c234aafa883473c9ef341b2d5f3418b91e3408d67233e2967d3352770132f1602932d668c932cd67a2327d0bbf325e7935325dedad3223209431fb11ed31da2a8031bbc99731b729e831893eab315dba67315768ab313c2d4a3119f46330ef637330c48c3e308a1e01306fd50a30695ab63061b6b3303f8f0d302944cf301f1110300306702fc493a72f2d16b62f1eac142ec97a212e49a44a2e1a4bc62d9081dc2d5853d72d50d1cc2d2273302c617b932be38a352b6906d92aaec3072aa5ee802a8688262a47a20a29bda966291b855028fc088e28d2f4ee2897b71d283abe4127e6a92727decda427bf179a27a8b0e0277019e3276106fe27213e1126f28cf226f237132680704725fe8f2625dd3e4e2564b82525188bba24d869ae24506d812385120022fb81b122d355e822b2dca121a954dd2185e138217f869721666e882129b3e220e6db571ecab6f31ec70c2b1e5c92251e26764f1d67aff41d6242581d440b471d0f11721c9d23221c6d19ba1c0dafac1c05b93f1b896fd21ad19afa1acb18b71a924d041a02d76f198bbdf218f9888618eb729218cb1bf518a1512118932e881888c35e183988f117c3ce47174046d21710c76b16f8e4b5165f7b58163d624f163a093d15c6ebae155666bf153b5a201506847914f19fae14e17463148f079a144cf5ae14485d7b14448b38141921b2139c721013176ecc1309f22b12407d0711dae22c1174a5d310f0755b10e3cb5910af276310523c7610290da60f5747840ef458e60ee9119a0e8eb73e0e68a4fb0d9a62630d40c3e80cd659ad0cd0732e0c8b88830c42c42c0c4111330c3fcd3f0c14e4820b2aa4750ad5b06609f067d809efa6b70995e8eb097751d90943052b090787f90889a23008835049088090f50857d1ae081b4b8307e1095807889ea1077fe21207178cb207119d3606f7f99006aa081c0653fdb70604108e05cf0ccb04fd2c3004e9815904e1ff4e04b51dbb04b3a0b204487cf004357ba00418920403af7e30037f7dff035483a1022bd3a701dd2df1017122310069afe9006422700063eb5c
  | 6 => 0xfff9065affed1df1ffebb35cffa71558ff8aaf68ff72b7f9ff54188dfef8349dfee587e3fe7da828fe6ed4fafe691bf8fe351c44fe15b5eafdd8c4b7fdd459eafdc99ce6fdb2edf1fd9bc52ffd76d83ffd393717fd2730a3fd02a2bbfcf18766fcd368d1fc8b3652fc8821ebfc733135fc6222b2fc16374ffc101f7efbed27edfbe3057bfbb31256fbaa583bfb97f312fb75d6ebfb75abe4fb6dfb68fb55a3a7fb4e455efb37dea4faff47a7faf034c2fa8164d7fa5d0bdbfa586c63fa56851ffa0f9e0bf9ec42a5f9cb1549f9ca0b71f9c8f4f4f96c6c12f94761cff93f4f76f91a5526f90f55c2f90c997df8e1eaddf8a47ec2f8a38cd0f89e8838f898d718f8679772f84518b7f7d420aef7bbfe14f7a31425f76c35b5f7152ec2f7143fc4f6c9f30ff6b19820f6919043f68aaf75f6875afff680ad66f66283acf65bd42df647e5eff5d6e95df5b0d871f5ac04d1f51bb096f5150efcf50eb45bf50b0068f50230dcf4f59c4cf4d7a1d2f4a4357ff48d3bd8f48b5130f476091bf45d6d3ff43fb227f43f6969f41b6b27f3fc2665f3f0757ff3bc2cf8f3aec063f358eb4cf3276798f3028a59f28eaafff27dc71af2773a36f25d707df259e4b7f25639eff233a5a9f1e09b49f1b5a413f1a43be1f1a3b284f1992e6cf184609bf182b89ef0f6ddb8f0f1701cf0c26c50f09e3f36f08b904af070d8e7f036acd7f01fcfecefeab086ef94e703ef8ce7ffef6d3952ef6150e3eed6c1e4eecd6f5feec62bf4eeb8ffbfee762359ee73edbcee60c8beee5cc12eee5a467bee39c383ee217ac8ee16c040ee089c61edf82c75edf77581edcbe982ed95de07ed920533ed6a2162ed69cb83ed225ea6ed0b3ee7ece788f8ece777c0ece1b7f4ecdc1b6decd2a2fbecba1538ec7aa056ec5a49b9ec5574f8ec434ce2ec3d8ea4ec17f122ebfb2d4bebc8b6b5eb7b0bb5eb74369feb73e0c0eb0c4ba6eafa42c9eaea36f6ea82c9e3ea528479ea315055ea28f3ccea1ea750ea1ce1eeea0ada6ee9d22fbce9cf844be9cc9013e9c93701e9bfe912e9af2a9de986bfa2e9723f27e94bc4e3e92ea456e92a7111e91b71e6e90d2d2ae8f32a08e8e59483e8aac07ae895b23de890b32de877b7c3e870a227e866e4e7e81e355ee7fd8330e7d78e6be7d78b3fe7d3b8fce7c6e1b3e77930b8e734864ee72cb6ebe72b9fd4e70dd040e6a69c90e69db68be61ddd0be60815dde5e73b8ee5d53d6ce5d365bbe5cfaacbe5ca1dbbe5ab5d8fe59408dbe54052e3e4c7674ee4b5054ce49618b3e47fa31fe478f496e472f91de445e26ce43e57e2e43e5527e3e42956e3e16a3ae3d23eb0e3848172e2f36aeee2783f5ee2723debe270ce22e224d25ce2237f7be1fd699fe1b870b6e194028ce167fc65e1566801e1299027e128ff30e10ca632e109e174e0cff1ace0c27497e07279d3e072630de05fa0f2e0509788e01ab647dfd03ef7dfb4aa32df9307f5df6f788ddf5801fddf2a7b4bdf243db8df1acbc7df13f6b1df08b5e0dec93618de9a02dbde64de2addf2448bddf17f63ddc909bddd92da7ddd926840dd6f9a3cdd1bf8f4dd14d835dc626f8fdc309a9ddc2162eadbb96078db91f5ebdb88143cdb11a228db10e8c3daa98703daa6ba76da5240a6da4cfeb7da4347f5da267bf2da1b1ec1da1a9277d9f1507bd9933e52d96a33acd92e26a8d901165ed8ec09cfd8a88219d85d43d7d85c0423d85509a1d8444b7fd828c4ffd7e5a4d1d7c4a964d7a7bfc8d796c2c3d795c198d73eabf4d7106bf6d6fc866cd6d11e27d676ca7fd664895ed6295fd7d611fdfdd5d6bf1fd5cf80aed5bb016bd5779fd8d564253cd50eed06d4a07e81d484e339d42a7ab5d40d33d9d4045eb7d3fb39b6d3f8ddadd3f0ad79d3d126e2d3bdb7fdd3a35387d39c73bed389c12ed3331de6d31060ebd2cc8e3bd21b7b19d21202c5d21105a6d20c4a5dd17d7027d1653f8bd0bb3296d0b65e6cd09861f6d08dab48d0844821d07d473bd06f5d30d05f7718d0495a03d029aebbd010db83d0028580cffc48a2cffad020cfeee649cfaf7ecbcfaf6497cf9f4d47cf4bedc8cf3f2ffecf2ff062cf22683dcee9a210cec867a8ceae0523ce7edf64ce3d07fcce10ab33cdf8fb86cde5b2e8cdbb34b2cd91666ccd70a155ccce7d3fccb66b1bcca12c4fcca10b98cc338407cc1a42b1cbf4c9b3cbe28e88cbd0dfa9cb94d8a0cb8f3111cb8bc5b7cb2fdb40cb21c637caddf3b8cac16828caaa651aca67187eca5767d6ca0df7dbca0867b8ca05bbc6c9e66fb7c9e39b55c9e20e35c9b94e1dc9a07654c96f969fc9529cafc9512e13c94d0275c93a4fe5c938fb20c909fed6c8f425ddc8b99469c8af02f7c8aade5fc89ad78ac8906a27c87a19a2c8588081c84cfb13c8140d15c7e4d8cac7a41ec9c79b4fa7c7931046c746111bc71cd85cc716eb69c6c3ecccc6957642c6672a1fc659905ec65931d5c6575976c638cb83c636013fc6295ec1c625393ac5ffc254c59a413fc595af3dc592951ac5466f6ac510d4bbc4eb823fc4d2a9dbc4668280c42771eec425d481c3d62b4dc3d56c56c3c9c4acc3c3b328c3c139eac39c6e59c39b1e00c38efc3ac3793271c34795c5c33b3fa7c2f77dd3c25559bdc224bb13c218563ec207b2cfc1fa5bc4c1e94d41c19fe68dc1991177c18a3d9bc17951ddc11f1da1c10486c5c0f525f7c0cd694ac0c99b92c0b66007c0ac9f68c0815c54c0775f51c06ee083c0666829c0588105c056ffeac052d33cc042e3a0bfccbc6dbfbc9cedbfb6e3ebbf74ca82bec1e570be7964bfbe720c4abe66e737be4af676be40d6afbe2ba951bdfa5893bdc0f928bdb30e52bda827cabd9f3821bd9153d7bd8685a8bd62fe0cbd5b4b3dbd104717bd026d95bcca1c00bcba46d4bc95dc87bc85bf6abc80d591bc6755d7bc40bc5dbc3aed7bbc254f70bc225db0bbf842debbc6077abbc345febb98fe0dbb93450bbb90bce5bb490bd6bb3937e0bb2151f3bb2088a4baf62bbaba95deeaba4e6d6aba4aa720ba25c818ba17992bb9f3cffab9e2ec15b9c39b22b9c3806fb99d5a48b97fd713b9252d49b91d4a5eb918f943b89718c3b892ad98b88a1e33b8624747b8569517b8534c3ab81ff817b7fa45eab7e1c50ab7ab8deab7a7bb07b797a2e8b795ade2b78b374db786628cb776413eb73c844ab7194862b713d96eb699e362b6697889b64b5ccab62569c5b6218e84b617e668b5c1e629b5b3b777b5a7c8c0b58d315cb5712743b5315467b51967ceb4f72a2eb4d3c71fb4b295d4b4a6e3a4b481e967b469b183b450418bb44c5f7ab4414068b3f715dbb3f2e92db3e1710ab3dfc551b3bd6dd4b3bc64bfb3bbd9e1b3720f02b3679461b32a5221b2a98935b201cae5b1ffbeb7b1e17448b1e0eca0b1b7a974b19f1bb1b169927cb160e268b13f2b0fb1292985b11dc35cb0fb612eb0d76422b089c91db076050cb07488c4b05a5cc5b03013deb02d7448b02b77bfaff854e2afc1b5afafb27c5cafb090b3af3d6866af3cb366af2bb5d3af19b175aeef4345ae8db3eeae876a9cae79e479ae6b4718ae24649cad830206ad5ae38bad4c6089ad3fafacacb248f9ac875595ac5e7edaac5a7dbbac59ecc4ac19a7acabf3622babe8150bab9e16cfab81dafbab81851cab7284dfab4ba3dbab2900f3ab062bc2aaf61295aaa18e6daa29398faa218457aa06cdaea9eb0be6a9c57fb6a9aca89ba9852981a97c9a1ca976b46da95bb345a946ff42a93537ffa90d7741a90bac01a8fa8b00a8b97dbfa8a118bba85b9833a85784aea83f4077a821ff58a81575a3a7d79ecea78bfda2a77fdb42a7422aaaa71a0a74a718f153a6dd9290a6ce2439a6ca6812a6b56133a6b0bab6a69b6e06a6499f26a623d050a616adc0a6100ce6a6069b29a5b901eba5a1e0d6a59f576da5576986a52d1fc5a4cb1593a4a95bf5a4789427a468dce6a4576461a453bcb5a44bfc3ea437f953a42061dda40eceeea4054f05a3d029cfa355bf96a33bcd30a3382268a32ed021a2e2ba1aa29ae308a2998818a28f15a7a276c723a2746e4fa257910fa22d7400a2258c41a20bdf71a1f84600a1b364eca1a9215ba16b8cc2a14a7b9fa0ca28a2a0a4f845a09512d0a0531793a04b9490a02d4290a0177e21a004500d9fe4142d9fccac629fa9707a9f219b0d9efae6939e7f17769e5328439e5095f19e37f0d89e1d59789dc19a489da98fe69d9338be9d8e84d29d635e509d4c68ad9d227c919cf9d99b9cf13a349c9441589c9275039c873df39c8311459c11d0aa9bea08349bb535b59bb3a5239baa06289b2bbdb49af4f9f99aec12d59acb45e09a7114b899ffe5c699afccf8998b894699720ed19931c3029913d6249901de7298eb1b7398ea84dd98b973b898803f329803611d97e6684d97e4f2b097c077ce977f0cc1972cc3db97287999972662d796f748ba96d17a4096c9acad96c567cb963d88fb96132a1e9579246c956b08df9552ba31955226aa952677d6950eae8b94ea3bb194b2bd80948a036994838a439469e8b4943aec6a941203139406309393dbcbf393a465fe936d5eac936cdd77932713a3931e054792f0eab292ecade392a1c8eb9276feaf9255a7ce91f3e27991db733b91b7ae249152b64a91509d589149a5d79140599191402794912e87ca90f8e53f90c69cd190b65acb90b22770909f74e0909bec63908e2e77906f74bb906732c39010035a8ffbcd168fdf3e9d8fd31eee8fcf34d68f9948108f97bb508f78a10d8f76fb148f5a902a8f53bb148f0c0b148ef7c1b88ed9c73e8e5003688e3268178e3208ee8e069fe28de541098db7d45b8d79b9dc8cfad4388cd7aba28c98ab768c6442d58c6051e78c5d3cbb8c01124f8bd82e368b8508a18b8289b88b80d2348b5865108b265ee58b03a3838afdaa018af9e48c8ae74a838aa064a289f8a65289aa525389734ab1895eb78b894b22c5892b46278919b6818912a3aa88e221be885be5d48843ff848836e6d3881ca59988142ff687dc844c87b1c32587a8089b87a6f9c8879b242c874d8a47874b928887142cea8705dd5686e774f386d4895c86cde0e886b54cce86856078867cc5c2865b65828651c26085c6214485b01b7185a53969859224e5855ac6408557c4158553e6fc84dd8e0b84d69e4284ce47dc84b28ec6847074fd846eddce845ec627840bcbbb84008f4e83c0170d83bca211839334db838782ab83835ae8834823b78329eb67831ade3d82fe230882f86a0682c0d13982aec1958255b67b8225fa9a82036b8b81ecec1481de55a181dd106781b8b34c81b3926581a6b5d38195a83b81027f438096dbef8069731e80509fe6803974d6802817c27ffff0c17fef432e7fd183737fb4af2a7f68cc507f64203e7f3ad3987f2484d77f10b2e57ef87b017e9881f57e6a29407e3a507b7dddbfa67dce9d847db5ad257db0d87a7da9b2bf7d52cdd07d110df17ce897087c9962237c34e7be7c348e167c2252eb7c0851b67bfbfbc57bb8467f7b91104a7b2e68e87b2793597afaa8127ad733fd7ad158737abffda37ab442db7a7e54bd7a6da0fa7a306dd27a2030d979fa6dd179e0758b79d7e62679bb57ad79aafea47966efe079482fb47937156e78f4fc0578ed6f1178ceb777788f55e5787fc38d787d4e1d77ff964377db2a0777d2d4a9779924bd77776e51776f5677776e082377602cfe772618bf76ef037a7690dace767f1c5a766494fb765e8eb1765cc9bb765c0596763cfa5a75bcd6ab75aeb33a75acbe4a757c97937551ba5e7537bb42751f038874a7a201746da220743933f77436f1e0741530b9740ecbd9740a1a067409890f73db419473c97e3d737e9543737b35b6737585dd734d86aa734bb797732fe23973088c6273033bca72f9ac4072d7a9da72b0c8d6728cf302725b7d7a725b379072378cd9722f87d771e0dfdb71a8d3f271793fb2715bef07713ab7367100444f70e1bf1770b1aa5a708135c7707c79a5703272827028b8fc700a7be66ff6d25a6fe12ccd6fc4bc0f6fa004f56f3b440e6f3918336f29e7ca6f0ab9976ef251236eef698b6ec99d436eadf55e6e7358ab6e6954226e3f25c66e06226b6e0093016e0030606df641446de7ec2d6dbf53526da0c9536d8463bf6d6a37306d55a0d26d432d706d2626d66d14ced46d0705d16cdca56f6cd635d56cae71686c73c8316c0ef12d6bd79bb06b9d1e4e6b8aca686b4b9cee6b3fa7ae6abb3b556aaf32c96a5b07646a36ddeb6a3010006a2bd4276a255e586a1939ba69dd104b69c129a369bcb60a698a3e78698415d76942dc5b68f9c20b68c5509268bf72666893109d68796f0e685269eb684a72c4684354f26807e5e967eb524d67d1294867cafbb067c36297676475b3675362a26746d52067230ad6671af5c866f5e32f66daf3bc66b0ec9666b0a00b66ad33106625e78d6618dd8665e8a95965d7d7bb65d6d96465b84d3e65309b0965207cf864fc04f864f4eb07648eaf44648c23dd648c01ba647373f7644f882c642bd8f763ea8ab863d7c08063a0138f6396e84b6369fda16364d20063446af36340d6d3633e325d62f6e94e62dcbe6f62db59ff62b78c67629cba036257506b62565c2162089bcb61f53ea66195cdab6171e23b615f6943611a7455610a2a1d60c63cc760b29ca1606eebd4602f3bd16025b74360179eba6007e4065ff055165fe9a68d5faf071e5f85b8cb5f7b29765f6db1ce5f0d305b5f0982f05ef757d95ed34a6e5ed296035e93e6015e8cbbd25e5cafe15e47a18e5e21d8465df8c32e5dd850b95dd0d9385dacfdf85d7b57dd5d7102ac5d3f68e25d3092695d176af25d016d165cf6d5755cf2bbc05cd635165cd3998d5cc719f85cb7df2c5cb35f1e5ca6c0855c9a421e5c99d7fc5c33268e5c1984ff5bea88b55be315045bc1497f5bbedcab5b8b683e5b6219eb5b40f0ee5b2e094c5b1dc4255b0268e35ae9fc975ad951395ad3b8f95abd745b5a8997885a5925565a384cd05a2402ae5a0f06eb5a06ede659b1670659ad3a5859162e9d58ddce3658bd77995893acc5588de38e58882bbb587b1f02583023f2582bc1cc5823de3457f6baec57f005b757ddcc7b57d43533579b3dcb5760f21156fc515556ec063956ceefb556c37f9b56b601db56b5b25956a43d0756a40890565dad6356574c7956269f6f5614adf05601f7155600857355f8e9ca55d1e75655b5286355b5185d55978d1255972de9558da728555fcb065535e39c551cf95654ff47fa54e38239547c10595436e6dc5367d467533d533152f4b39252e5f72f52d8f62f52ba272852ad464c529f4947529dc26c52976dca5284a4e3526d38635268617f5219193e51ffef6351fb9c5551dce69351ca9ccf51adb356519b1ac2519558e2515e0c88515dcb4d513c2c265106899b50f81d6250ece3bb50e3df6950e2d0ff50ca642250a990bf50a8581d50a183075092c6ab50699d73505fe4f9504e2ba850278f315017d8104fe4f8af4fa744f94f9c92f14f8b3a094f7fd0e14f615f704ef104a14eb371014ea691594e7d27544e73ceea4e6b02514e2f109c4e29579a4e1a71c94df1becd4de1eabd4ddc50834d8cbe074d8c2d104d875e384d7b1e8d4d3a2c6d4ce47ff94ce16fd84cd2bd174ccdbd004c8cd4774c84b93d4c7de4274c6d1f1f4c336cd74c2710634c03f0514bf4fa184b6b82174b448d2c4ae8de6c4ae87fe34a8f10624a5a54074a4874d04a32394a49ef915b49ec651249bd7a9d49a0108e499f976f498a7afa497ad04d495664df4943cca04911e141490ead3a48bbefdc4842d517482cf8de4818245d4814438c47fad01c47bb7bc3479f8a534771b6cc475a13934758ac06473d6bee473abcf44722e57e471812bc47058a974689a9d2464135bd462b95a64625d3cf4608219145c41b9045b9719a45b2ddc545876ec6452a00144510aa6244dbec3844b42f5844a9ad17449833534497dd74447c822a447ab0cd44531d9244321de743ffa50b43b7ee01437beb73436a52fc43567f06435512a3432e4bd0431c930542f635454296338442911a92428e5fc142349ec3421d3d4541fa907041e69bc841b73b1141b4e23d419e67d9413d0b21412b20894110239f40991630405883024052940c4045362d402cea683fc2ca1e3f8e83ba3f79a0553f57f20f3f4cbc903f3fb96d3f10715c3ee9e4683ecf5a433ebf24413e71829c3e6fdce53e682fca3e3b5a813e34295e3e1d3b1d3dc60bb43dc12a913d939c313d8c25243d8875be3d8256093d7ac8f93d742e3a3d7345943d733e603d701ade3d6254963d60722c3d52e5ee3d30ecfd3d21fba63d198c4c3d196c413cd20a243ccef8c03c44848d3c2711fe3c027b273bc980b43b3e5d4e3b380e8d3b2ba7d73b2a7c223adaaad83ac127b03ab828ad3ab0dc923a48e0c83a35522939f43a4e39edb2bf39ea16b639c0a275395eb729394c7bfe3931ab1f3929a91a39209c9c38ecb4d738dc673f3893e1643887f8fb387299e5385dc68838544a123837f365381f105f3792bcdb3776bd663764ff53371b85c536ce0be2368f0cc53638d4e9362be7cc35ce791d35a4bc0c35989efa356d2cb63562f8ac35575102350e0c3f34fcfdbc34bac5cd3441ca6a3425d78e33c7470e334dffd232f5191432cac288328f717c3289fa59326f63dc32428c0232315ea0321be99b31f2a0f131db707231981b68313f59cc313456673133b2223128b7db31034e3f3100307530ef637330e93ad230ba942630ae7260308a1e01306f0eb13067dc253065a2e23013d8c92ff29b5e2fdfe8ce2fbcef4e2f9369052f87e86e2f80d4922f7d32772f5cc68b2f5077482f35b4202ed1d9582ecc50832eca92132eb8879d2e8224372e7acbfd2e622c6e2dcc9cb42d93b24a2d5a117e2d50d1cc2d3f10892d285b6b2d2273302d02afbe2cd27d622cc9d95d2cae26d82c4816192c3b48262c3a41c62c345d9f2c2fea4d2c1d11572bf2d05c2bb41ff42b98f39b2b5cfadc2b2142aa2b1215402adc929f2ace80b32aad655d2aa5fbce2a9f4aa92a66d2d32a5da4ae2a2ea57b29e0d890297383fa295a63a129391a4029268664291cf7442918c3a328d2f4ee28bd1280288d3c57280c13882802f2d227decda427d410cf27cb1b3e27c7707627b4020027b0762b276106fe271cf83a26e87c8926d5056526afadba2684bfd126386f692607afa825d9ebd025d1749125bd39b0259ce31325957a1f255a8a7c2537db7a24b9c2f724b7190e24b2cc2c2495b7642470dcef245bfa702438be88241c3b8323d3b43523c49a592392b14f237ffebf235caf60235042d1234850c522f08d3922c73ee622932e472279ad652272d39f226332ab223e96f62238ddf4222d3ee922203de4221bc15221d42e7121cf5a4721c412dc21b64cf0218927a9217f8697215a580e213e1d09213a6b5a212bd88721168c012116525621125f53210b607620f4065320ca0bb920c81b7d206e9406204de6ea2042f331203b0e3020140bc220113fea1fdb5e171fa2f9131f8e11781f3dc69a1f0062c61efeaec31e6e40c51e56cb0a1e1ad7541e14e1eb1e06e8c41de80a111de7791a1dc377fb1dc23c791d80ee811d79d2eb1d48c1c61d3e77851d3752201d1e1adc1d0f11721ce7348a1cd930311c4a6c641c17d3171c13be931b926dbb1b8145831b3c52f21acb18b71abd0e2b1aa2782c1a88927a1a8762c71a6c29811a6b988a1a17a7eb19f1430b19c3da3a195d4fa1195326a81952a0c119420b8e1912d85118ff36c918eb729218cb1bf518a151211888c35e18805190186b1a01180f2b65180baff31804f34f17edec4d17e3c18e17b350a317b135dc175aba2b171b9df516e4f5dc16196d77161895fc15deace715d8f3e515bffdf61589be391541757e153311a614d08503149f516814941c44148214de147732ca14448b38140b334a13e9de3813e3092213bb0056136e55981369154c135de6721327958613267eca12c156fc12ab2b55128ed5b5127b6158126bd85a1243afb812420a1412206e7f11ba9766119bab7e1114efa710f0755b10ef9ff510e8f49f10e5b84810af2763105436b51011d7c60feef40a0fdb94030fd986fe0f9761760f92609a0f572ba80ed9f5030ecac4470e619ca90e55dc750e4b2d850e2431b10dfe755a0dfd907b0db7bddc0d9a62630d42c20b0d35dfeb0d18f64f0d0551190cfe5a380cdfd6950cdcd2d00cb94a0a0c8b88830c7565460c65a6590c4bf34f0c4111330c2347730c22d9670c14f7040c1026d70c0c9e5a0bfcc2c00be1922d0baf41560b8381a00b5d51190b3d594e0ae1106e0add923c0ad31e820abbb3e60ab656230ab3c3d10a8cf0880a1c728e09f8f7c609f1b2b209a9dc0c096f90f2095dd11909513976091f232b08faf7b508e8a2de0895ab2a088ca45708769b23086b862f085d21720852e93a084a59d507f9010207bcf64007aa5b28078556130771c44607284c420719bdd60719ba6e069710dc06808df20677c80706659692065c956b0649b51f062c691d0629f513062154980611169906102609060b986c05f7750a05e3c5a905e1ca2605c878c005695849053bc16f052ca74405186c7404f8c12c04f1900904eb910304dfedf404cb5b1304a9222c047e913c04208d1204194bca03ff02d303f8887f03c58b210353c170034d36430318ba9202de94fc02d301b002a096d0025934b302542927024c98300237295001f05ffd01ed77b901d3d62a01bffa5901a9798f01a4d9e0011fafa500ff66b100f35b8b00eb912300e781a000dfff9500de14b000c98c8e00c3dc2400b1a0f900815332004f2a3f
  | 7 => 0xffca75eaff81fe20ff490154ff434db8feec28a0fecea591fea14304fe3c9321fe352992fdf60097fdecd272fce99165fcac2508fc733135fc6222b2fc4c4044fba4b00bfb9b414cfb5a4902fb569e3afa3edb7ef9c79d2df9a2abdef9691994f8c7093ef8a47ec2f898d718f8795081f8000ab3f7eb2834f7ab6947f762e1f9f721df13f6ebdd24f6df7095f6d77e89f6c3a4b8f6566caaf6225c0bf6020163f60161c6f5f2606ff5ed3904f5c80bb8f5bc6cadf5aaef16f5457ab4f52c71c0f518556df4bb064bf4a18d17f459397df3d220f5f3ca3bf4f3a33986f36a8bdbf33226d7f31d4639f2ccf45ef28f908af2773a36f1fd6e89f1e5f8cef1aa0518f1961688f152a5bff1421a1ff10900aff0d7ef8af09e3f36efd99a28efa700dbef2f0f0aeec62bf4ee8bc4f4ee6177bcee3351a9ee31a5f0ede124bfedaa56e9eda6d5afed3ebc2ded225ea6ece48da1ece1ce85ec7aa056ec5a49b9ec53ab84ec17f122ec0f7f54eb9e5929eb942113eae9e7efea7423a0e9a89b3be96821a9e94f2bbae91b71e6e8d0a342e8c23f6ae85fb2c7e7d3b8fce7c9fa72e79a610ee7790bfce77236e6e74a2e1ae6f84310e6b5ac8ee65084c0e60a8f1ce549c52ae52ad942e50e91c8e47fa31fe4782263e43e5527e3fed836e3e36479e3ce4d8ae3a568b5e36ac1c7e3268f3ae26922c7e1da5b49e1b35f75e1566801e146eba0e1299027e128ff30e0d1efcfe0c50dafe0c27497e0a82413e0947edde06c0094e0509788e01ab647dfd03ef7dfb27537dfb2072bdfa00225df70bff1df3e6f1adf12af64deed4237deec7eddde703e32de4583e7dd80e076dd560f3fdd3909d0dcae50efdc8a2579dc1bd21bdc1afb78dc05c8e7dbfab3f3dbdc63d8db1483d7daa8eb9ada267bf2da263ea0da06f5cbd9bb96e1d9b0825cd99ac630d986a2ced968ec5fd8caef33d87abec7d738df9cd6fc866cd68b153bd60ac23ed5e356ebd56303eed45309e8d41080f6d3f1032bd3f0ad79d3e4dd05d3de5803d3c734e5d3883423d37c4bbad37ae125d319dd31d2e34656d21b7b19d1f849c1d1f48a28d167f280d16387b3d1421bbad12af2f8d1060608d0c864e0d0b65e6cd0a48314d0844821d080b52fd062969ad0174fb4d0025efecffad020cfae5561cfadf1cecfa56518cf723344cee4d170ce7edf64ce46d3b5cde5b2e8cdd11e20cd5a4312cced2fdcccd68f98ccce7d3fcc7fc86dcc7118a6cb18ba89cafb637ecaa45c8bca0fdb2fc9d713b8c9b94e1dc9661726c9529cafc938fb20c909fed6c8aade5fc8336348c81c69a1c81a7ef9c7cedff0c7ce9732c79a643fc78b542ec74b5ac1c6e81915c6b69561c691b822c6519e31c61dd8c8c60cf4e3c60667ffc5ec9e46c56fc912c511e667c40006b0c3c5daa0c3bc5421c31c15c8c2fc671bc2f07eacc2eac5aac270bbf4c265efadc25559bdc2482d88c1875a3ec15b174bc0f8f94cc0f4dae7c09231d3c076b6c1c076a589c06b4936c0494301bfe4a2c1bfccbc6dbf8a5b14bea4e68cbe9b796fbe7964bfbe11f7acbdc0f928bdb82195bd9a0837bd7252c3bd5eb214bcbdd21fbcaa9fafbc80d591bc39ee43bc0e7a84bbdd9739bb66bc34bb4f3647bb085e81bac98fa1babbe4b4ba9f7ffcba5650e5ba43bb6bba28b7a6ba1e27a7b9ad0ad4b99d5a48b99743a6b9766957b9629384b9594b84b92336a4b8cf80acb8c1131bb8569517b825467cb816bb19b7312fa7b6902b3eb68298b7b5b2ad44b55a510fb4f72a2eb4a965ecb4990f3db44171afb401a79cb40190d6b3dfc551b3b8d07fb343d7fbb32235beb2fea656b2f5976eb2e72fc6b2b9a914b2a9f990b24d9334b22930a4b1b7a974b1a2fdd7b1583786b1219609b0fec805b0d76422b0ab26bdafce8884afb090b3af3cb366af2123b4af174205aeef4c38ae57cdd1ade16e6fadb5a9bbadaa4c8aada9c040ad4c6089ad00368bacf96175acbd5471ac7f6d9fac37afe2abec71a0ab8f79f2ab74d29aab25f08caa8bb435a9a12bc6a965ece8a906cda1a8f35305a8bbcf52a8141102a7d79ecea7b9a87ea7a093a5a78a677fa77fdb42a76054aba72ba187a6c24bafa5bce291a5aaa8e2a5a0336fa5576986a4278fbfa41375eaa3f768c1a389fde9a2b19606a278cfd9a276c723a23d32eca20e0d2da1cc35c5a19fd8fca14a627ba0ffcf1e9fa9707a9f7f5d9c9f1e5eda9efae6939e5328439df646479d8e84d29d83ee8e9d76e1169d759d809d72c91e9d487be69cdc303e9cc828e99c2a05539c09476b9bea08349b7406939b2a7d709aac06259a531a9599f9498a99e85f9e99da347799cc9b5699c52f0899b88c8a998ef01d9924dd069921c2e398a00284987ab008981e1d7097f8260397b69fb797590c0b975067b3972b9c229703612f96d6c38e9596e0989589898d95196b64950f54fa95087fa6945c97139458c95b94458dd094108a1d93fe0e4c93f595f293e7aece934611b4932faed592f0eab292335b1f91f6150091bad71a915026f191375593912e65ea9115b37190b22770909f74e09049749d9010035a8fca31248fca1b448f5535438f5273c78f2272d48ecd87f78ec865a98eb07fbc8eafb66d8dd446618db4f5e18da6c6f48d82fdc38d7219de8d52c8eb8d2c88118d0f04dc8cfad4388ca8270c8baf25e08b8d928e8b8973b38b265ee58b24dbab8b1590558adadb878acbb2138aa064a28a816c0689f8a65289da8a938942e5408936f689891c5f258900550c88a895978818a3498811173087f8df4c87df6f5487dc844c87db8d4387d06e3187a8fb1b87a8089b87013ccb86b97fea867cc5c2867c05768638b6fe85a07e9584f8c04584b8574e8418f6e68403b68d83e98a8e83baa588838782ab82fe230882f86a0682cbe12f82a8df3e827e710e8231ca3e81fa74e181b3926581122fcf81027f4380db8e5280cedd758044efb07fedaca37f2cfeae7f10b2e57f0953f77f01b2a87eb82ebc7eaf17857e95598b7e85405e7dce9d847db0b2207d14574a7cd3eb6b7c48ab887c3046847be6b2777bce6e407bb12d217b66cc977ad733fd7acd067c7aa9383d7aa338367a6cc0597a5995db79d8ccef79b2fe1979aafea479a5db897995c8f27966efe078e6974f78ceb777785a435c77f80aaf77e57cd077db2a07779dfcb776e90c0476e4ed5f76cafaf976c75031762a10d17628b5e175bca1c975384f2474ad21717424409973e2455c73dac25973a6abea735bda2b733cd44a73033bca72b0c8d6725b379071c71ea17150c8117138bdaf70db967670890764708067fd70236f217012dec46f90a9826f7935fd6f44637e6f373a016e5a73a96d8f138f6d0705d16d013c9a6cc0f0cb6ca303ed6c910c3b6c7a493c6c79b2a66c48a1816b9d1e4e6b7596166b31d3716a9857726a58da766a54959469a257e7699aa079694cbf4569112878690852356879697a67f9167d679e5ee4679537bc67198d0e66fc8c7566d8b50466b6416c6630f6b465b84d3e6546dbed64fd88ea64fabdab64d8d3a064cf875a6455ca9a644e561464415539638afadf636e6c66632875d96326e9196315a97f6307ced662e9bdf362cfa67562b99a8a6268f507624f5378622b3998617b834d6104baf7608a0201600f1a4f5fec6a845f82d4775f675bff5ef2be6a5eb58cae5e50b0265e0d32f85d6c2e8f5d02787a5cda508e5c6168e25beb139d5b40f0ee5b3627915b2a51f55adcb8105a94d3d05a1556555a06ede659e0f0295962ef6c592152ae58e6f1de5893acc55865cc0b582bc1cc57ba47015760d780571288b156d7518056b91930568797cf55e4e44455cb4f8955b5286355972de9556d836a5533d1225524d604551cf9565491ad0c53dc39dc535b70f05343dcf3533d533152b3b2a051f95709515dcb4d5144daee50a03bba505c49934fc7fc634f8b298e4f4e256d4f203e134e6661c64e028d404dfccec34de1eabd4daf5ea24d3a2c6d4d245b2a4cf61da94ccf0fd74c7c9cda4c5de5404c336cd74c0c7be64b8ec40c4b2852864ae87fe34ae099084ad36c124ab546884a8f106249edbc7a49cc28234904240f48530bbe47c861c047ac71f6479df9a2476f68854704b3a646e107934697ba2b4689a9d24688da094666d7a34662b8e14631514845ea655945c6baa245086d7b44eb1cd044c9e4ff4410639043c1a04b4399a9af4353e9d8432f32be4299e7604258cb0c4221fc8a42028674418c8ceb417719f6412ff71c4110239f40edf72640e4ce9b40b637c84096339a4065639e4052940c3f4aa1cb3f2c4c173e4a691e3db48c213d6c3e143d50576c3d21fba63d196c413c88efd43c4ef9953c089cd73af3a37c3adaaad83ab0dc923aaa23913a811d843a401a5f3a3fcdd439e99f1d39c0a27539a80b4f3977d7223966072d389207d7388b32c1381b51a638113eeb3802a1c03777c2ec36f3ffc936d0049c368f0cc536861717366bec38362c2abf35e589ea35ce791d35846c6f3500608c34bac5cd34a9a21e349957e63441ca6a33be699a3314e694330a3687328685a2326995df32627837322313ca31ebddaa31d6cf573187f0f73142a40d313c2bc1312dc18e30e93ad230a698bb3086033e302905c52fa8b2c82f9906042f893a0d2f7242cd2f5077482f0aa5122ef147b42ebd37152eb8879d2eacf1ee2e792a602e62e6c22e5aeec72dc77a992db330772d9e34b42d961baf2bbaef952bb30bfd2af01fda2ad492bc2aa5fbce2a8b7f1e2a65f0562a5e1d7e2a4b9a092a452fa429e67a4229c87fc829a3dbb92961151f295a63a12946a33729265bb2290dcd8f28ac271f288e75c3280b3e2227743f4a26cc80fa264954f1262cf03526269b9326112c9025fc662c25a84707258f1d2c2495b764245bfa70243cb73d2438be88243785e62421f47423f8cb3c23b6bcfa237426782335b69f231a67d222f08d3922c73ee622aabb032238ddf42235bf2222133c9c220c551d2202fcb321b88563218927a9216b7e4c211b5ad921168c0121125f5320be60f320bba55620709da12042f331203adc6a201c02402013e7061fc29aa01f931e1a1f8427e11f0062c61e77adac1e1e3e2b1e1ad7541de981d01dd7a2991d79d2eb1d2ec5381d09fe161ca10f0a1c1784a21c0ec25e1bd202e01ba752261b2eb81c1b00e4951ae9415c1acc99b71aa740851aa2782c1a18d79b19d0638619974f5a1953495919489f6319420b8e1914fbde1912d85118b92ddd18a15121189fd82b186b1a011838dae017e24b5b17c14bb017b2d78c178ed2d4171f63da170b193c16f980c516eee21516e5accf16e4f5dc16e4406c16abc0ce1685630e1625614d15d8f3e515c3cc8c15ac6b0e158830e21575c9911541757e149f516813ed8c5513e9de3813e3092213e1c1d513bc18311392461f1369154c131db18312e71fd812cee73612c156fc120dd6c21200b06511ff0aae11e50fcf111b52ed10ef9ff510e213b71076a3ca1029ee080fed2bc90fb63fc70ec73c560eb9a9eb0e713b0d0e69d8a10e4756760e400a5b0dc47ff20dc39b8a0d7ce0880d20f15d0c4111330c230f2d0c1994220c1726c40c01c7ae0be377db0b718fe80b21eaa40b05eb2f0ae1106e0a84b51409aba9c6092b56c908fc5a7f0849f396069cdc6c0659f051061e9f4504f8c12c04dfedf404b7e5a404b376a604927c08047e913c0381c9270310025b030c604002c4e1e9026107210259bfdc00ce3e5200c3dc2400b1a0f90091dd870061ab2b00162bca
  | 8 => 0xfe352992fce99165f7eb2834f6566caaf5c80bb8f518556df10900afee31a5f0e96821a9e8d0a342e7790bfce6f84310dfd03ef7de703e32da267bf2c60667ffbcaa9fafb3dfc551adb5a9bbaa8bb435a77fdb42a5aaa8e2a41375ea9d487be69cc828e99010035a82cbe12f81027f4380db8e527b66cc976f7935fd65b84d3e64415539608a02015eb58cae568797cf5491ad0c515dcb4d4e6661c64de1eabd4d3a2c6d4c5de54045ea65594110239f2d961baf2bbaef9526cc80fa1e77adac1e1e3e2b1a18d79b149f516813e1c1d50e69d8a10849f396
  | 9 => 0x149f5168
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0x1221300000f33100002220100000a210000010332
  | 4 => 0xd123400016323100029734000005a31200001322000014ca2300000e3420000132240002c930400003c31300012c20400000423200007f34000007663000015510300014c103000084a030002df100000334304000241212000129103000015331000163340000049313000129a130002323140000f62420001cb2140000132210000bf2310000213230001f93240000032040000502030003631020002dfa030000102140001e23040000342030000042310000841030001f334300004d2410000c62420001a23140002a234100004132000017b34000017732400004f3020002df10200016531400014c1020001693430001363140002dfa1300012530400012c2030001296020001291000000fb2310003362030001c33430000d034000024a2240000b221300011320400014c7200000803040000841000000761030003362040002aa6310003631000000766020001193040000102130000761000001291010000513240000102100000313040002aaa1000002b31300004b343000107342000155101000004224000155a0200014c1010001972240001633300000c43410000ac224000003200000155a0300009734200016922100016321400007600000033f20400024a2040002062140000d13420002963400000f93020002d910000014c7300002aaa3000019723200011321400008e2410000353410000d5234
  | 5 => 0x4c32100013010100012a10100005a22100033510300003535100012634000024f6400006263540002cea340001305030000a42040002ed2040000e43500001972030002eb3500001717430004af2050004eb21000000721200037b62400031e10400005b3500005ad1020005a73050001a73120000fc10200000d3510001587410001557430005aa2050004b535000000635100005a2250000003510005ad1000005fd3250003b43400005f0342000553b400002f41040002cea3100003c20300018d31200021f3140000d51030005a43510001357430005dd3540004f42040000cd3230002076400000ccb420002a02140003532510003112130000cc10200058ca2000017564100046b2310004f92120002d71030001ae2510002406100002ee3130000bc1010000bb1020002ce1040001ff3310000fcb310000b910200016c2530001fe61000001731200074935100004f204000130a030001fe6400001ca2150002393530001d320200003c20500014c31200009f1010002a310400032d2150001443010005121020004452500002037200001b72240004193400005903510001c3a200004883510001a9214000203a1400008a1010000b96300000861020000fca04000130f210004fe3520001c37300003602310003351040000cc7430002a722500007410100032b1030004193500000d1302000130f0300006b1020000bc7430001b63150001ca2140000bb74300019d3310000671020001fea230005adb0200011125100029125000004d3030002192400004ef3150001b72230002d7a0300032d2100000f82020001eca340001c374000027d2150000ef3040001e03520000402020000b91010001a92130002572510003842050002a31000000ef2240000093420004d5102000667304000171642000333b020000e42130001c3a340002e91030000676300001e62150004d5b400000c122500076b2040001556400005d13500001eca320002d71010003bb21000031e7240000b96130002ce10100005e35300050835300050634300006b7430001fe1030004162050001356420000f43300001a92150001842140001c3a310001ec1040002f53500002a31010000013100005d57040002ce61400048d3400004dd3540004c225000069c3510000ed3050004ca1000002821040002ab3150005aa2030001c310400037bb320006072200007533500003e1a310004c92100003e1a400000ec3300004b83540004b73540002c43040002641030000623010000762040002923510000563230004a034100053970400013062000013435000001723400048e31500044c2200003b4350000130a230000092340000bb64200008f21000017821400005a22000009131500017562300008aa040001711010004073300000fc63000076fa040003792130000f4350000767a040004032500002071020000e72400000073120000fca340002031020001fe10400058d31200045835400038420400002d2400000cc7200003f430400040e6040000e33500001ec1020005d835100002f31000032910000044635400056a35000003b32100072925000016a2050005d13400000b9a0400075334000013561300007464100030835000020362400013010300006b6420002292030005a920400031e10200042c3250001c31010007786030006d220400042934300004b2240001ee3410001a13510000baa120001ec6240000b9a34000074a0200003033100031723200031e624000130e130002503120000ce22400031723500027d340000130f1300073b2050004133410001322150005673020004103540000fc1040004552200000453320002ceb210001e621000067110300009fa340004e13500001c36140000741000004003520003fe3130000e43300006da34000000035000037b1020003ee35400000320400056a35100021923100027d350000067a0400004b2210003e431500026362300015421500039435100021232300063b3050000fc6140003d33540003d235400037631500017510300017110300030d2510000bb1010000ba102000067a340000b910400041620400052174000016023100037b1000002a731300012c2040003bd3520001581010001551030001a63400003b33540000032030004e310000009f1040000b125100032b10400001633100005c20500015c210000154210000067a3100013510300008a104000463640000264741000130e2000012a1040004d720300030e35000038935400033635000003c2040001513520002d7b410003e1b3000038335400007410200031a31500037a32100020a33200006710400004422000031e10000036935100076f6300002e910400000320500076763000013f3500005552040000d820500009325000029d3500003543530004337040002d7104000203b320002e96120004db3040003363040002ef30500034e3510006c63250001d02200003433250002e910100033e33200033d3540002262040001d02500002de3150000d51040001ecb1200033835400055f712000171a010003b52040000cc10300032c3410002a83510002c83250004872050004a4351000282b400000bc1030000bb10300044b3500002b43030000ba1030001c3b2100025d7210003153150000e2351000203a1000002d2050002a310300030735300049970400030235400030131500073b2400000e03500000fc7140002fd35100009f1020001602210004742040003da7040002f335400006e3230001a33020002813050004773510001293120002641040002ea3250002e83430005193310002e433500008a1020000861040004673510002dd3350004d72050002a3b0100024933000013574000026310300025d10300024625000007410300037c35000006b10300052110100044b35200006710100051f1030005ada0400008f31200026361000024010300005823100022835000012e25000008335100023030500029a3250001ca21000029635400004a30300050310400009f100000226325000135b030002071040000676140002631010004f92050000cb31200027e3520004f92040001feb400002f4a0300027b3540002783540002753250002743520001ec1000004e310100026c33400020710300019f35000024010100002f3210002603520002b222000015562100012a1000002573430002523240003f735100024e3540003f135100024d3530001ec1030002453150002d131000000f3100000b961000023a3430002363530003dd35100003b3510003bc2240005391000001d330300022f3540000fc1010004a61030002b43020003e72140001c3103000222315000460210000130e0100049910100021c35400021a34100021835400006e3130002113150001ba21500016835000046d33100020c3540004e37430001a33040000ef314000202351000158b4100039e3520001f03540001ef3350001e935400017510400006c3400001e43540001a134100045c7040001d83540001d63510000ba7400002d7a2100001a3120001581040000cc71000037c34000005e3130000d51000001304030001593500000163230000153230001b83520003232500000073130000cc1000001b53520001972320000af20400061f2020002f460400015810300006b701000433101000086a3000013050000032bb020003443510001711000001993540002d9304000067b210005ad63000034d30400049221400013330500013510100012b32100014120300012a3040001883540001293050001253250001863250003213510000d82040001833540000762030001301000004991000005142250002ed2030000f535000042d20400016f35400016e35400016d3240000d5b420000ed3510000eb3500001653540002d710000016434300033930400015d32300031ea020000fc10300075c2030002f53520000513300003da1010000eb31500014b3320001483350000fc1000001463540000cc10400012c20500003535000012d25000031eb020000833500000bc1040002d73410000733400000cc1010000ba1040004e364100012f3430000cb3050001273230003492050000c130300011e3540000ba10100011a3540000b91030001183250001153540005c2250000086b410004aa22400010c3430002ce10000029b352000130f200000b960200008a1030000f93520000c032000008c35000009f10300009a3050001ba2100000b961400007620500008f30500029b2140000741040000b91000000d63530000d434200006b1040000cf3540002ed2050002292040000bf34300078421000009f6010000d5a3200006710300029b2150000b53210000b33530000b13430000b03540000ae35400033570400042d2050004602140000ab3530004872030000676020003b520500033310100026472000000031000039e25000002a3500000a13410000a035400004230300032910200005a21400009835400003631500002d3210005fe1000005ada0200008b3540001e6214000067100000320230000084343000499a230000813230003f135000001730500007a35300037ba040001f4351000009305000158a2100006a354000069342000086a210000643420000633540000613420000122130007533300006d72050000583540000553540001f420300035234000004e3540002ce10200004635300004435400076710200012a7040001c835100004134300031c33100076230500003f3430002bb10000003a3250000383510000373510002f463200045ca2300076f10000032974000052110000002b35400076710000074f3030000283540001b921300063020300002335200002235400002134200005c20300001f33200001e35400001d342000550310000130e030001a63510001f420500046021500001b32500022920500019c3520000fcb0100031ea0400000d34300000b3430000073320000063320000023420000f43400002e974300040ea140001a633000032b6410004852150003c831300019720400017f35100039932500013500000017c35200025d1000006642500000fc3010002f720400065d20400020710100012a0000005ad62400024f10000016c35400016735200045c1030003e1a2100064d2230002401000003783050001583410006432230003d93400002e91000003bb21400006e2230004692250000fc00000013f3510004d510400026363100012e3520000f132300016130400012220400008ab0300044c2250001092040000d500000069f3050002031030001fe1010000bb1000005383230006e81000000cc0000001113520000fe2040001ec1010001a63500000bc0000000bb0000000082120003bb2150000b90000006df1000000ce22300012a7320001757200003296420003162140000e73510001a13420004182130000e335100037b6300000e03510001c310200046f3500006192300004f42050000d935200009f0000000bca120000822040000d133100037ba340001fb3310002a724200031eb3200008a0000000ac2050000860000000c03210005ad72400015810000013571200065735000045c1040002e964200004832000027d2410000fca3100015421400006b0000000c122400000a3010002c72150006d720400000723200030f3500001c8350000335a23000130f230002bb64000031e630000130e2300076b205000329a310001433300001b931300017110200061730300021920500005c20400066a35400031ea340001a130100037b1040002f4a2400021635000037b72100007635200013050100015810200060810300015510000037b72400007235100007135200065231300063a2040002c721400037125100005a3530001304020004c3251000135102000123305
  | 6 => 0x34e31400014ea410000e07250003336050000886050000dd75300002f33000016ea030000303240001a71040001673050002011040001006500001ae2040002a8a5000008073000007671000003db20000343353000324b4000034135400022635000023f7540000b61000000a920400013531600009a3120001f9104000003a100000e87100003bd70400009b101000161a1500000e3610000047050001502610002a926000013461000030330500001d3300000e62040002a320400006010000014d26100000b363000324b2000005cf1200001a35000000a362000076b2000003da2000005ce120000ddb41000158a02000168a340001ec10400008810200012a31600033310000019f20300019f2200000766140001346500001931020001273160000c3a5200008010200029921300000e204000161a450001fd2210002982030001f4310000333a04000076b510001543400002de36000001d2300000dd10000021f753000157a310000b67540003bdf0400005c4000001da10300019c214000303b0500005cf42000312340000158a320000c7b4300014eb510002b17050000ac75400009c630000153a230000c3b120001d51040000b43620001513400002eaf100001daf3000002b20600024070400001a1000003143510001dae4000014ea230000d830200030f35300016eb4100016eb5100005c401000023e040002cb10100000e206000324a20000191215000287204000108b5100008562000018d21400027e1040000b820300033c3600000fbb31000161a4200010b205000138a050003b010000009b7540001d57130000886020003043650000e31000000c331200030235400004f1000001c01040002f71000003d03500000a82140002cb10500016e1030001fb751000108650000023f340002922050001be10500016b3610002cb10200004a102000023e340000a520300015f310000182204000168104000240a200002db71200004510200008875100004d220000013202000134715000023e210000fb31500007c3120002b11010002f310000004210300004110100008075400016110500003d10100026e213000161a41000039100000079725000134a3400002e20400009cb250001ece2400008eb30000080a430001bfb21000020331000099b540001537040000e3b2100015c35100002350200008810000000460300006670500000460500005e6300003232040000737250001581020000fb620000091b4300019d3500000fa62000028723000015310300014e62500016ea2100007736000015362400024921200010b204000108b3100038d2040001a7101000281231000085b5400014e1030000fbb1500014e62400008d350000023403000057330000080b230002f1a020002d63610000acb3000016121500005b3500001833310000463020002863500000607510002b1703000138a4100014b1020000553130002132030000231020000e3620000134a320002a036000001a1020000e062000018634200008860300026030500023f1040003881000002cb35300005f3010000013300001931030000906030000235040000a6231000140102000039b5100002340100000220300006620300013e1010000331000002b1100000108a320001be75100004f612000226b2100003a331000042725000041754000076b50000060b4300003d7540000f2360000039754000154350000134104000214100000134632000041a420000fb71400010b206000101a23000339b400000236300002211040002b036500001a60400021f10300028c6020000ab3260003123500002ac35400013531500002e20500000e2010000fba340002a81000000faa3400006a360000041b120001d77120000f4a2300027e10500004fb310000e06130000b665200000410100027e102000226a3100008ea4000030934000009c10100009060400020d10300034e3300000ac65200004570400012a315000033b5400026e62000012731500001a75100004aa010000e8a230001222600000af3130000737050000e3a340000cfa0400026e102000296364000079604000163104000080b530001cd2600000413120002923520003bde20000084b300001611020000a63200001081020001743600001fb10100003832100009b6510001306140001ca35000005cf100002fc3500001ba21200006830100028b36400015310400002f2300000906530000d22050001e53510002b21000000117530000107540001011030003a220400002f32300008e65300000c7530001493510003037050000de3600000886520001c620400010810100028635100008465200014e10400002b3030002823120001616250000806520000643010000fb1040000fa1040001ec50400014b1040000796210000f410300002234000013d34100027e35400000475400000375300007665100024f2060001be71400013a34100007362300035c2500002bb230000333203000315260000150320000153b5000014820600016371300000cb42000080b13000274352000221b5000001832300019e3400000e810300014010400028d3400001da50300021fb400000173340000f41000000cfa310003132050000e310400013e1030000aca3100023725000003971200006665200009ca0400024b3600001ece43000138101000041b520001bfa320002d3a3000026b312000158b5100024060400026525000000e205000114260000134102000076251000003b420000fb1010001beb31000042a3000013010200000c6500001da40400001aa5000006333100001aa3000025f36500002725000021010500001a75000020210000009ca340001b33620000cf10400004ab200001dae3200009ba2300035430400004a65200000b26200001720400020d10500004565200002821000001920400013861500008eb210001241040001afa320000426230000416510000e061500008e61000003d65100001e350000214305000134624000080b43000240b3000005cf140001576120000396500000fb71500024c35200024b32500007e362000084a3400021010200002a30600006b3060001ec4030003397300001022050000012100001fb10200024061000005a712000079a340000aca2000017133000014b753000024360000138735000242352000158b41000041b32000370330000076a230001ecb4000010171400005ea04000073a4100027d3100001b036000010e1030002303400000563150000ac10100036a30400005aa030002b27240001592030001081040000533050001da4020002343050003bc25000023635400014eb410001b62120001f4361000214b050001ed35100003372000013461500009b10000014ea51000066a0300022e36500011923000013e74200003db40000076a40000084a3100004ab0100001a65200010110400010010300017134000007020200005ea3400016861300013410100005ca120001f31030000c3b0200002d30500004fa310001b3352000023f3000009c10400009b1030000991030003bdf2000005cf400001da1040000fb10500004fa340000fa10500036e3030002e4350000023e3000004ab310001d51050000906240000f410400004aa310001722100002481000000337300000a6214000045a34000041b42000168615000161b4300021235100003f3610000841040001d76300000031000002ec3620003332050001df3060001e21020000b5306000042a4100003da230001d71030000862500001a03400000791040000ed2200002e13610001d510200037ee200000e3105000108a3100005ea3100007610300001b33000004ab500001d110200015930300004ab51000033a230000042040000e0105000023a040001c01050000dd10300021d2200003ed10000006660500002034000001821300016871500005cf32000161b02000004651000042b210001be35100006610300038e360000045a3000004f7120002cd3630000553620001f53620003763520000cf10100028b33000005e1040002b82100001c010200005c102000023a340001daf2000005a1030001e21010001ee3620001be1030001637500000c310500001aa34000394b54000226b3000004f1040001631010000b6602000100742000079705000084b5000001220400002b2050000fa704000214b02000033a2100004a1010001e27140001a710500004aa500001e53530000451040001636130000a03210000766130000062120000042030001e0351000084a300000353300000cf6140000421010002ef30300035e34200031236000003d10300003da100000b61040000767130001be1010001eca100000391030001cc2600001d63260002f76250000ac1040001d11010001a76050000427210000bc306000333603000023a310001a7103000010a230001d033400009436000003310300008eb500001cd352000157712000076b400001983610000b6603000183212000138b2100014b103000158a310003d0330000023f1400029f3610002303500001637100001022040001c835400009ca0200005c50400005ce430000dd741000023f040001bea310001c43650000c3724000042a40000004a230000b135000009b1040000991010000231040001401030002a120400013e102000283204000090104000100b2100001a10400008e1040000e425000002830200017d360000138103000004205000088101000168b520001b73650001293600000851010000841010000796030000e13010001386350000801040001fe204000023e2400018d21000004aa20000130a310000791050001b0353000023f240000761040001ae3650001ad36500017f2400001ab31400003d6030000731050001a83540002a120600000f20400009bb200001173520000101030003a33050003ea20500000c613000394a030000846140000fab320000acb5000004f71500009a3620000661040001512400001c53600000203500001631050002147050000003600001611030000601010003cc23000005e1010001616320000cfb5200005c10300034e34000005a1010000041030001973150002893600000ac1000000763500000403400001793100000397140001f3a0200004f10500020834000015310500017f34100016e6130003c836000004a1040000e071400027810000016310200009c72500016110400005ce30000045100000033b1000009975400007360300026d3030000fa10000002e20100014e1050001893140001531000002037240001883520000ac70400018536400022c20500004210500004110400003f23000005e61400003d10400005a61300010010200003910400037e64200016161000014e620000085754000042b2000009e3050001a770400033110000003310100004a70400024f20300014e1020000ea3510000493300000203600001f37140000456040002f372000009c610000388b210000f922100014010500013e1050000f9225000172364000321b300001611010000a63300001a7a0300037ef2000034420400016f3640002412030003352410003803500003422500002140000000231010000832200001341050001346140001301050002832060002ed3620001dae100000e310100003361300005ce140001daf1000038610000013e1040001b136000001a10100000c7140002353610000607430001653160000dd1010001593310002f7b1500005ce1300016236500005a75400035a6530003503600000c31000000046040002e03610000e12240002f22140003552050000a634000020300000013410300004fb010001301030001a7a0500013b301000042b100001fe20500009c61300015a362000023614000002205000138602000156353000388b410001313600000ec2020003526410000fb614000017310000388a230000111030000101040001f02400002132040001d172300000c1030000c310200014f3640002971000000f12600000ea331000039b010001f30000001bf7140003da30600014c3210000c36240002d3b5400004f30100014a36400033965200000623000003375400004f61400028c10200019d3400003336520000041040000031030002b57520001463640000b73600001443530000737030000846040002f421000004330100035520400005cf300002b63610001fd22500014136500015371400013f316000084a50000101105000100105000100b4100003930100013c32400015d2100001011000004032060000396130000353230000fe240000240b20000023e31000136335000137301000091a200000fb1020001042500000fa102000084b210002f42410001313540000fa62500034d34000009525000010110100012f3120000aca2100010010400008eb4100010110200009c10500034010000010536000009910400028c6400000c9303000023f020002d372000004ab3000037735100007a3500001293610002903310000911030003bde030000fa30500032636000026e100000039a510000e81050000fa10300006332100012531600003d610000108b410001223530001bf0000000e310200007b24000001d32300003da50000085104000339b500001d171400001831300008010300011b3520000dd10500000c74200035520600011a31500002f340000119352000076750000042b42000340a31000004a0400011735300001833000008ea310001a76040000e810200008e1000000693600002cb10000011435400024f2040000a93040000e31030001053040003003100002303600003eb203000076b3000011035200008eb3100010f3140000dd1040000fab050000e01030002a12050001eb36000000374200010a3040000dd1020000736050001a62040002ac3600000c710500008470400000e3030001022060001ad204000278b2100004aa3000005c7400000601030002ea64100027425000005e10500010435200004735200004ab410001023640002e433000010034200005a1040003332040000ff364000041a300002787250000c71040000fd3650002eae10000011b4200005c5030003391000000c71010000c330500007a34000003a3600000b61050000c310300039a3600000997100000f9336000004a0300013f2040000f73260000901000003c736000005aa0200004f71400009ba40000168a020000f13540000262010001576520000b66120000411020000022040001b03610000ee36500005c404000088b5100028d3500002d31000002652600001992040001903010003401010001d82500000ea3520002633610000b61010000062100000e736400001ab3000004aa2100005ce32000023b210002b2a030000e43510000331040000397130002d72620000c3b0500004ab2100009b1050000ac6040001bc3600000b62030001f12400000dc36200024e3500000192030002af3600002912310000753500000911050000901050002473410002141010002aa326000042b3000008e1050000d735300024f2050000d63510001a72030000d532500008810500024875400008eb4000009c1020000841050000d13250000991050000843500003f875000005ab510000ce36500008010500009b1020000faa32000004a0500009910200031a35100034d35000008e62300020a3100002393410000cc3640000911040000cb3650003201030000235010000c73430000791020000911020000901020000c83010000c43530000c23210002a865300009bb5000007610500008e10200008061200005c4020000851050000731020000881030000bc3250000bb325000085102000084103000023e020000801010000313400001630000001a72050003f4260000138713000333a03000045b500000b9354000076a300003336210001a7a040002603600000791030000661050000b531600017a36100001a7040003bdf030000b1351000076102000352f100001192050003a1100000023e1400004fb520000731040003f8b03000060105000010101000035230000068303000033b5100000c1020000aa30500029762000005c1040002a626100006660200008860400028d36000002350000022036200020363100006610000023a35000034d3600000cf6520000a33640002803160001c535000009b70300004a10500006010400009f3540001e210000009e3150000451050002af34000006010200000310200005a105000085100000076a500002b5b2100000820100005c10100009c3250001d710000019d36000026420400025e252000003610000099354000042102000041105000073b40000096324000163a2100010063000003d1050002b5a340000943620001b13500000d12040000923540000391050000913430001f3630000312330000041a0200008b36400004a10300014ea0100020275100002340400014eb0100013f2050000143100000451030001f63420000863510000853540003eca2000000520100003433000008135400019920600022733000007e35400004210400004110300015636100007c36200034010200003910100007a3520002eae13000278620000316260000045b300000773510000753520000743520000331050002eaf13000163a510003d7351000214b32000072362000033102000071365000167360000267205000070365000203b5400025b31600006d3340002f820400006c36500033d3300000fa7050001d162000001a10500004a60400006936100002830600006836500001d36000021e31000006733500002e20600000460100001ab500001bfa0200008472100006333600006232400006136500006034300005cf2000005d36500005b3150000231030000e42600000593650001af1000001d77540003bd1000003201040000583120000573140000553630002b510400001a103000052364000050354000041b0200007671400004d35300003821000004b3640001bf63000009c61400004935400004836400002360200004636500001110500013136200001010500000c105000333a0500000420100031d20400026720400004032400002033000003f35400031525000003c36200002f33100003b36400000924000003a3610003eb2050000c765200004fa0200016b31000003731500003633500024065200001110400005e6520003bd50000025526100000c1040000111010000343610001233610000041050000101020003336040003b01020000847500000031050001213630000231000000323250001203610000a830200032936200000c101000283205000278a3400013b36100002e3540000c370500005531200000462100002d36400007220500002c33400002a3150000796050000293250000283320001323600000273640000031040000253140002f31040000212100000041020000031010002f11050001a7100000392a200001b236100022665300002232400002035400001f354000076a2000001e3520001af7540001a760300001c36400001b3310001093310001ecf10000023f2100001010000026720600009c715000028303000382a200001e92410000163120003843600002851030002db1040001001000000153610000742100000791000002912140002b5100000154360000013351000012351000091651000276351000190341000248a3100010620400015370300027b10300016810000036e35000009634000027a10200000f35200000d3610003d436000000c3420000cf00000010f3040002016520003393300002781040000ee2040000f136200030c20400000b35400023fa2300005cf430001fb62500005ce2000000a3150000093240002031000000c70000000083620000073530000022060000063240000c30000002af35000013a3100001ece10000352e10000079a31000088a210001a720400000536400015710000000334200000236400000132400036f340000076a2100026335100022ba340001d82600002d03600001e1326000106206000297614000349b500000de36100022823000016e6200002db7130002f371300005c5010002b11050000b600000036236000008ea4100008e7210003f3260000221a230001fb72100006e31200018a22300005ce40000130714000384340000352a20000240a310001e26500001616410003a56030003bd30400012224000033f3120000af3120000047030003bde040001da6410001d76500000116420003442030001616150000c3a320000383100000faa30000324b3100024810100017b22300037034000015863000005e71500016875200025e2260001e630500005a71400009c00000003db50000065221000099000000042a5000009060500013810200024010400023f1030000234000003a5604000157b5100009100000006670300014ea3100005cf1300001730400033eb500001eb30500006660300028ca030001301000000513040000b73620002b33610001ac35000014e7250000880000003bdb040000a920500019c231000112204000042b4000008500000015f361000045a200000041000001fba340000b66050000af36300015c361000023e3200008000000001d2130002db6120000c3a0200022b1040000731000000a7363000352f030000790000000c93600000235030000b660400005c50000021b36100004aa41000149341000285104000130751000191241000221103000073000000240a300000047040000337140001022030001eca2300029220300021f102000042b50000042a510001386400001d1a03000333a2100009a3640001532230001af65000000460200021010300007661000013d33100027b1040001d7a3100020935000027a10300020d1020001a76520003a560500001f20200005e00000021e31600014e22300033e33000005c0000000883510000e061400005a000000080a130003031000002eae4000014620300010810000000c630000203b31000157b3100007e36300004f000000023f310002303300001bc30500004a00000013075200039720200001ab100002cf204000138b030000013100001fb10400000c71200021322400013035100039f3630000420000000410000001ecf430001a5261000021320000224204000079a210000182300000390000000933600000841000001e27130000fb1000001c0a23000076a5100008ea30000023402000080a5300029f3600001612410000330000001ece200001793160001ec10300039035300026a33000005ce100001687130000223300001daf320002f3103000004a210002f11010002bf3500002393510001f126000037e50000012c3210002613060002a8b300001afa310001083310002f161400009bb400001681010000512040002ba71000034f3060001087310001ece130001da1020000463130002412230000e0100000023000000161a3200024010100000c61000023f10100027e7540000dd720000042100000041a320001087540002b1b210001ecf1300001a0000001a7a3400006f32500003f3620002db10100002b204000085a03000339b3000025d3600000e061000009b6030001e92150000fab3000025a3600002db613000324b500000047230001dae1200026e6150002e720400022b10500034336000006332600005a73200035aa3000016865000034d330000073a4000002e203000056361000352f200001daf120002261020000533600001ec4000001fb1000003a22050000c3101000349a400003273050002ae3030002211050000262040000fb7250003211020001c01030000fa725000285b5000021f104000041a520000bc3050003941000000110000000f47540001d510100001000000007220400003371000000c00000002436200028834000029a2040001052120002ba75000006b3030001576500002101040001753050001536510000397320001992050001da5040000ed3120000b61020001b235100020d1040001dae430000e875400017a23000027ab4000034330400003436000014e6500000ac10200031b3060001062050002573600000cf6300000040000000030000001afa2100003da40
  | 7 => 0x14a2300001860400000ef32000020b60000026a5000001640400000df2100001b105000003f02000013a31000031721000003f4100000570400001a104000021a10000015a21000016f32000008630000015b40000015b50000008604000007b10000000a2100001eb2100000976100001f350000016102000016f1000002ab60000003e42000013a60000032606000015103000008721000025603000018106000016400000003f01000007a2000001d70500000cb2100001fb6000000ef15000003e01000029e0500002270400000771600001f102000003f3200002bb30000004605000035606000011a2300000162500000de2000001410300002f100000009b25000021f0300000070600001a713000007764000035604000004100000013101000005760000008b65000003f51000015a20000010a1200002bb50000013a6100001ae2500000a640000016f02000016505000027e20000003400000016e5300000062100000fa2300001975400000ea1200000cb4100002560500000721200001f330000007b5300002971400000060400000ca2300001ce5000001710500001040500000676100000350100000576200000af1400000340300002f606000029f04000005360000004b62000026a60000003e51000011103000010f4200000350400001ea4000000d40400000f70300000476500000ba34000016e10000008230000010e10000010102000006b54000026a3000000ef42000004a5100000670500000df3100001050300002450000001b70600000c35000000f103000002330000016103000010e32000033b5000000e10200000910000002260400000273000000aa1200000d101000003753000008a21000015101000004b0100002b10000000c10300000276500000e50300001bb21000003e4300000d50200000170500000ee32000002a4000000de2100001eb50000017606000001b21000032605000014105000004b3200002fa30000021f10000003b42000013102000010400000020a4000002d70500000172600001d102000002b2400000b10400000c10000000ef3000000af3200000e50500000ee5400000d50500000de53000004b30000021e04000001b1500000a102000016e1500002aa50000027e50000007a50000007a40000000725000030606000002b4000001a101000012104000016e13000019a60000024f2000002ab20000021e1000001eb30000024f3000001336000001575400001a613000035100000025604000013b5000001110400000ae02000016e5000000f721000020a50000008a0400000bb6000000af02000009a32000028360000000b6100002aa20000014764000009a34000010104000016f54000034604000013754000008a3400002560600000160500000f10500000a504000029f2400000e10400000ae43000016b4000000d103000007b6000001b705000029f5300000466000000c10400002065000002bb4000000df30000015703000028100000013b4000000ef4000000de50000007a12000003f2100001fb30000029e03000002b60000001b30000008a31000004b31000029e5400000c703000028705000012753000027f1300001d704000004260000022a30000029f2300000b105000029e23000011750000016f1400003260300000910400000df20000029f1400000670600000130600001b101000005b21000008104000017203000008a30000010753000006a23000010e14000004a21000005a34000030100000003f0500000a10300000872400000ee15000027f23000007616000027e23000007a30000004a32000002b30000004b51000005750000002b21000027e0400000ee1400000710200000d742000001b06000007614000029402000004a3400001b70400001770300000c751000008204000018102000027f50000027500000027f53000006a21000030603000015104000025203000018101000029503000016e0200000df54000029401000003a0100002740200001b100000002a3100000b75000000ee30000010e50000013b2100000862400000b76100002950500002710000001410400000610300000662100000510400000535000000170400001310400002962000000ae14000022a60000002a50000027503000027404000021e03000001b10000001a3400001910000000ae13000027e53000004104000024f40000027501000010f1500000060300001af04000013a30000032604000003f3100002876100002da0100000910100000870400001710100000771500001831500001ea20000012103000000a34000003101000020b2000000810100000210100000ee02000003502000005604000027754000025100000003e21000027e14000004604000002100000015a4000001010300000710400000470400003060500000861400000110400001050400001c65000000f10400000b70400000e10300000d10200002ab4000000130500000e50400000c101000024f1200002070300000350500000d503000003e53000031b5100000df40000017314000010e42000000104000035605000015603000004725000006101000027f2000000e40500000110000000bb3000000510200000d40500000160600000f60500001cf5000000876500000ee42000028760000001b0500000de31000024e4200000b101000005a60000031b2100000410500000060500001ae20000024400000006613000024f32000015b2000001ce40000001706000020a2000001760500001040200000775300000234000000274000001561000001fb50000010403000026764000026100000021f1200000a503000010b4000002fa3100000310300000e40200002db5100002d60300000210500000d401000016f30000022100000007b40000022a5000000e403000006606000033100000007a60000024f1000001976000000d40200002ab5000000a40400002db0100000960300000471400000610000000ae3200000f106000029f20000006754000021e4200000e10500000575100000d105000001106000029e2000002db2100000c10600001972300002da2100001f750000024403000021f32000009606000027650000008b32000007b3000000f10100001664000000761500002ba3100000d10400000472100002450400000c105000007613000002a3000002db6000002d70300002db61000000105000029a0300002830500000a402000003e0500000b102000008706000025b6400002bb2100000b350000021401000003742000003e03000010f50000002724000010f3000000b10600002475300000ee5000000df1000000f100000009105000020a6000000b10300000a104000024e4300000f70400000810500002140000000f70500002da6000001f730000021403000003f5400000f31400000171500001970400001ae5000000cb5000002b10100002150400002aa4000000a10100001cf1300000b100000024b4200002376500000c35100001cf4200002b72100000710300001936100001772300000fb04000031b6000001cf3000001cf4000003560300001ea60000022762000015710000000761000029f0300000ba3000001566000001b60300001ce43000023b0400000e63000002175300000b36100001cf12000021e4300001ce12000020764000015714000008b61000015a60000022b54000006104000003f0400001f764000005101000005a30000026a40000021b42000019b6000001db3000000c603000021f0400002a60300001cf5200001ce1000000af03000033b3000000410100001af2100001870400000910600001c401000004614000004724000027e0300000b604000008102000008621000020610000027f0300000b76000002bb60000009102000034100000009103000003102000026a3100000810600000210400001c502000000704000008103000004621000003503000007106000007b50000020603000009704000002721000010e2000001ce5200001eb6400001af2300001c50400001db6500001ae2300001af4100001ae0400000060200000710500002d70400000110500000710100001af50000003e3100000962100001a50000001af53000025a0300000810000000c721000024f1500001536100000610600000660300000510600001a402000016f40000009325000015a5100000010100001db6000002610100001a100000010e40000008365000006105000005105000006102000004106000005103000002b1000000bb5000001a50300001336200001cb4300001fb4000001a40400000160400000ae1000000060100001ae5300000410200001e61000000735300000410300001860500000310500001b721000002106000016f5000002a610000021f15000020b21000007610000003e04000016f42000008a32000003104000029f05000003100000002102000023a23000028b05000002103000003e0200001a754000019761000009604000001102000006354000020710000004625000024e30000005351000005b50000022a31000020a5100001bb6400002db20000001101000008605000016f12000001103000016e12000008726000004321000002b50000007b20000019b54000020b41000003e5200002aa60000000102000020a2300000cb4000001eb6000001f10000002561300001fa3100001eb4000003110000001cf02000016f5200000070300000010600001cf3200002d605000003342000018b1500000010300001af2000002140400002f60500000232400001640100000470500002da20000020b40000022101000010f1000000f30400000d71000001ea2300000ef0200001da34000010f1300000131500000ae4000001776500001650200001860600003210000001640300002a240000010f52000005a50000013100000016e5200002010300001cf1500001650400000871500000ef1300001f10100000771300002025000001e710000028b3000002a71300000510000000b36000000df41000017b14000000361000010e53000034605000035203000005b60000010f1200002a710000010e1200001af13000007710000031b3000000fb60000010f43000031b4000000ef5000001770600002a61400001675300001d10000000de4200001e10300001d10400000ef12000016e4300001576100001ca1200000ee1200000771200000de1000001a650000017604000033b6000000761200000ef4300001e71300000df32000001a30000003f43000003f53000019703000010401000016e3000001ab2100000860600000572100002870400000ef52000006604000013762000015b5400000df5100000ca5000002771300000172100001c40400001af25000004a3000003060400002950000000e40100000350000001ea30000033704000010502000014b64000015713000006605000010404000009361000004221000013b5400001526000001e613000025703000024e40000010505000010e30000009a21000006a0300001c10200000af1200000e50200000ae12000021e0200000e40400001ba2300000d50100001276400001ab4100000d40300001c50300001936000000ae03000016e4000000ee5200001372100001aa2300000e400000019a2300000de5100001176400000d50400001ce3200000af40000003f03000003e3200000a50000001ce30000035a0300000af42000000705000015b60000013b6000000fb61000012b53000034a3000001ea50000010e5400002d60400002f604000013760000018a3400000a401000003f42000028b6000000f765000017a03000010f4000000620300000c75000000e75400001c50500000a100000015a5000000d753000015a6100000060600001710000002810200000c76400002071300000de43000021f5000001af43000006703000010b53000021f02000007720000007a10000024f5000000a50200001ce0200001b10300001f72100001962600000a40300000020100000fb1400000ae4200001a10300000200000001910300001fb2100002710100000cb60000024e50000029e0400000db4200001a501000018100000034a60000004a3100000862500002910000001860300001ae1300000fb2100001ae0300001cf10000021e50000017a2300001af03000001000000018104000004a60000010f20000016f15000031b5000000ee4000000a74300000de4000002a64000000de30000013b30000024e20000004a6100001b70300000960500002761400000ef1000001a50500001ae54000020b5000000000000000ee10000032723000006704000016a1200000eb30000005b30000027f04000000100000007320000015a23000019b5000002a703000010f32000026b3000001710300000df5000000af1000002410000001eb20000017603000000a31
  | 8 => 0xf02000000f41000000e42000000f01000000e01000000f32000000f51000000400000000501000000403000000e51000000504000000753000000e43000000b42000000f21000000f05000000a01000000404000000f31000000101000000502000000e21000000505000000e53000000103000000e05000000742000000e03000000f54000000f04000000102000000503000000405000000e31000000401000000402000000105000000e04000000104000000100000000e02000000e52000000342000000f43000000f53000000500000000f03000000e32000000f42000000000000000e41000000e54000000f52
  | _ => 0
def Z_I (s : ℕ) := bar 267 (Sgen 267 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 5 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 5 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 114 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 114 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_300 : span (Z_I 5) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_450 : span (Z_I 5) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_600 : span (Z_I 5) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_750 : span (Z_I 5) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_900 : span (Z_I 5) 44 900 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 944 0 = true := (@span_join (Z_I 5) 900 0 44 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_0 : span (Z_I 6) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_150 : span (Z_I 6) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_300 : span (Z_I 6) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_450 : span (Z_I 6) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_600 : span (Z_I 6) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_750 : span (Z_I 6) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_900 : span (Z_I 6) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1050 : span (Z_I 6) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1200 : span (Z_I 6) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1350 : span (Z_I 6) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1500 : span (Z_I 6) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1650 : span (Z_I 6) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1800 : span (Z_I 6) 134 1800 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1934 0 = true := (@span_join (Z_I 6) 1800 0 134 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_0 : span (Z_I 7) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_150 : span (Z_I 7) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_300 : span (Z_I 7) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_450 : span (Z_I 7) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_600 : span (Z_I 7) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_750 : span (Z_I 7) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_900 : span (Z_I 7) 131 900 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1031 0 = true := (@span_join (Z_I 7) 900 0 131 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 54 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 54 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459572464988924144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 267 9 (fun x : Fin 6 → Bool => (2459572464988924144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (4 : ℕ).testBit i.val), by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

end Leaf927

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459572464988924144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [11, 0], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [13, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 14]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459572464988924144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_130133__k10

theorem PEqualNP.Outside.V_meta_130133__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459572464988924144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459572464988924144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_130133__k10.upper, PEqualNP.Outside.V_meta_130133__k10.lower⟩
