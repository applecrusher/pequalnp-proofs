import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_129582__k10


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

def rows_I : List ℕ := [1, 1, 1, 3, 3, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 33, 33, 33, 33, 33, 33, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 38, 38, 38, 38, 38, 38, 39, 39, 41, 41, 41, 41, 41, 41, 41, 43, 43, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 49, 49, 49, 49, 49, 49, 49, 51, 51, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 0, 2, 32, 0, 2, 27, 34, 0, 2, 32, 0, 0, 2, 30, 34, 2, 31, 0, 2, 32, 40, 42, 56, 0, 27, 40, 57, 0, 2, 27, 30, 34, 40, 42, 58, 2, 27, 31, 42, 59, 0, 30, 40, 60, 31, 61, 2, 30, 31, 42, 62, 27, 30, 31, 63, 0, 2, 32, 48, 50, 56, 0, 27, 48, 57, 0, 2, 27, 30, 34, 48, 50, 58, 2, 27, 31, 50, 59, 0, 30, 48, 60, 31, 61, 2, 30, 31, 50, 62, 27, 30, 31, 63, 0, 27, 30, 40, 48, 56, 57, 58, 60, 27, 31, 56, 57, 59, 61, 2, 27, 30, 31, 42, 50, 56, 58, 59, 62, 30, 31, 56, 60, 61, 62, 27, 30, 31, 57, 60, 61, 63, 0, 32, 34, 40, 48, 57, 2, 32, 34, 42, 50, 59, 0, 32, 34, 40, 48, 60, 32, 61, 2, 32, 34, 42, 50, 62, 34, 63, 32, 40, 42, 56, 57, 59, 61, 27, 34, 40, 42, 57, 58, 59, 63, 32, 40, 42, 56, 60, 61, 62, 40, 57, 60, 61, 63, 30, 34, 40, 42, 58, 60, 62, 63, 31, 42, 59, 61, 62, 63, 32, 48, 50, 56, 57, 59, 61, 27, 34, 48, 50, 57, 58, 59, 63, 32, 48, 50, 56, 60, 61, 62, 48, 57, 60, 61, 63, 30, 34, 48, 50, 58, 60, 62, 63, 31, 50, 59, 61, 62, 63]
def xs_I : List ℕ := [0x2d80d20d1e16c069068f08080820da9215d90b498581280d261604a020041f807c07ffffc03e03fffe0607ffff0000fc01e0c3e01e07830f80781847f, 0x37db844eb49bedc2275a4fd04f448f1f7e9a1bfe97f7892ffa5fde24be2e5fff8007f80fffc003fc07f807e00003ff0001ff03ffe007fc0fff801f878, 0x39e1e708081cf0f384040a0a0000eddc191413add102000eb744080024001ffffff8000ffffffc0007fff8007ffc000001fffc000007fff000001ff80, 0x3df1f78f1f1ffefff7efea8a8a28ffffbdffbbedd5a32a0ff7deecee240400000000000ffffffffff80000007ffffffffe0000000007ffffffffe0000, 0x3ffdffefdfdef8fbc78f8b0b0c30ffffddffdbfdf7bb3b8fb7568ca824041ffffffffff000000000000000007ffffffffffffffffff80000000000000, 0x3efeffffefff7f7ffff7ffefefbef1e7e1e7e231663c33c8c598f0cf08489fffffffffffffffffffffffffff800000000000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x33
  | 5 => 0x388
  | 6 => 0x818
  | 7 => 0x442
  | 8 => 0x37
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xfdc51637fd125aaff992d194eff62483e3051f3fdd19ac0cdc70e6b1db9c2f3ad7e01ca4c259b514bbc57c86b734b279b49ec77ca8fbff739422de8993f35d519108c7618f9abf938f965cc58ae6c2d68a61f23d891eb9ef800d1ce176be01b768734fc463648a7f5da194db559598cb541ee01052bdcfb04e67cda04c7a0ca0456de82542b920543f2150902b69531e2b16ecd32a5482a127f9295c24e94bff24c27dfa2352c4f62164f0ce1fd3df831dbdc4df0fc9985b0e9b73bb0c760e270a028702036e4e740355d772
  | 5 => 0xffbd6d22ffbd612cff3c8846ff36f407fdc51637fcd60e7bfc11c0c8fc0543bafc025566fbf231d5fb8c0a7bfb5bc403f9d633d3f9b2def0f94fdd19f8a6fc32f88352fff7e8ea38f71e4739f6f48f69f69a727df690063cf60c0c81f5823ae8f552dc4df51b8b18f4f7d1edf3c3bde1f36b07e8f2f8bac5f22660bdf20e34bef1bf55d1f19d6c86f1708dddf14c6553f146357bf0d15c5af08f76f6f0796cedf076c1f5f0032072efd337f6efa42831ef46a5e0ef41c7c4ef268251eee95aedeed70784eeac515cee295ff1edc7ff41ed867b8ceceb80e4ecc1325fecb9f0b1ecb8c507ec75fb4aec13860bebb6ca9feb79297beb0a3c39ea741197ea2e84ace9cafe75e9997bc2e956c1cbe92b9d4fe8c1e0e0e8a0cfcae89214b3e88b0c9ce882be41e7b4c629e7672c7de7612476e72d35cee7231fd9e6eabfc9e6cf9471e6b67a00e5963913e57e90f3e4c70fe8e4912a99e48f3fc0e3dffd08e3b33c0ee33a7b40e30f959ae2d3b358e28b8a70e1d8a34ee1a5330ee19a5337e16eb12ae14051ade10b6515e0a850ace0599015e04faff6e0424443e02e4208e01bfc7adfe34299df5ff3d5df307dc5ddf5b32ddddc2938ddcb102addad25d6dd6c160bdd5efe64dd4adbb5dd19ac0cdd11fe6fdd0a3c17dc78e60bdbdc7779dbb34705dba77e86db722cc4db56eb3bdb43a6a6daf4e9bfdad44b7adab059d8da65e8e1da3a49e3d9f247ded9e11848d98c15fed92ac9a8d915528cd905fef8d90226b9d8ce45d9d8c00564d8b62ee2d7d3f3a1d74f2308d67d22d3d5cb105bd5c020d1d582bc3ed561311ed5605545d4f4ca17d4a77222d4a7389ad47f71ecd46b83f2d3f50239d3dae771d31399d7d1d8aa5dd1387df6d0e0652acf9d0abfcf7d2cd4cf5c04fccf5bed99cf27a643ceca9005ce99b443ce14e3aacdcd2c10cd7df5c6cd7a48e1cd25b2b8cd0d6739ccdb1161cc54054ecbac6f7fcb176f2dcb0b6074caa004c8ca4f893dca499660c98aa680c97c052fc91f944ac90dd963c8bc358ac878c289c81676b5c7f5659fc7ebf32fc77f8412c6d81c17c6aeba32c6865bb0c6455de0c6242a46c6131ddbc5ff7443c543d8e6c4f00f89c47bc1bdc44626d7c3971309c348b005c31e8eacc2e28430c262edbbc259b514c2595a0dc22bfcaac228492dc21249cbc0c16731c02fce10c01a81a4c00b4bf7bfe586debfcf5829bfae25eabeb996a4be532cfebe3feabbbdf297cabde42bcebdc9a82abd71e06dbd01bbabbcf6faa1bc669444bbc57c86bb8e22b2bb382ea7bb34cf8abb1530f8bb0c7a8cbb0be779bab35e0ebaad0c4abaa4396fba42e9efba0804d9b9b4ab4fb933fd63b92eb4eeb916db9fb8149b39b7a9bc4cb7181c5ab710d035b68fd8a6b5ab6d37b55edcb4b4b4eb1ab4b1d1cdb44ebc16b4495fecb3ef679bb3e23a52b3b2f21ab33149f4b2f4e020b2e3b08ab2cdce28b29c874fb27337fab1f2292cb1e527f9b051bb4aafdf1344aef1a094aec92bafae832b4dae633a98ae2e26cead20bae6ad10018baceda9f0ac7f9b25ac0d17f1abca2913ab76f061ab07fcceaa611d43aa0450a5a9fc9feaa9f49a9da9e2fd6ca966a41ea9369f1ea8e6a50da8d09b04a82b0c29a810c94ea7cd2847a7aa61dda79dd3f7a775cea6a7408904a7177beca6f96d2fa6e8a25da6c4ee84a6b4eb07a5f31a11a5d24048a55449e4a4b80cf3a4850f25a3d05792a35f7f5ea2c99d95a2a165c4a261dc53a24371f4a23f13eba23dd0a0a22feab5a214ee65a209b5efa1f7791ba1b78390a1adefe2a1a52cc2a1378105a0c3ff91a079cb1da079bc35a050337f9fedcc559f8463e59f6322289f3083319e6a4aca9e4671289e3f6e1d9df2345b9de18e679dd7465e9dd5bf0a9dc360919d99e35c9d77bea79d6890e99d1e3dff9d15d8329ce66dd79ce51fec9cb669f09cb54e799c8d3d2b9b2cafb79b2039459afe08eb9ae2b8879a4dd1a299977fc498e81f2098ab041f9848626f965819bc9602ab5796014dcd9589381d953aa79a94fa4c9894ed0e3094a0f329940d115e940a751c940105b693f35d5193b5f65093b5176a935a24d4930787ef927da616925b18f0924975f59238465f91ba299b911ba23c908f5995906045918fa6511f8f31bfe48f2e13ba8e8a3d628e538cdd8e0b9cf48e00d4c88df004818d56c6f78cf0f08a8cf0bc6c8cd5ab958c8305858b7c72b38b611f3e8b2dcbd48a63ac2f8a38ad8a8a2c41bd893793418920d99288fc3d008808438887d16ce187cfebe187cbc1fb87a5c13a878741df87655f23875ffb368721be1c86d16d5b86cee441866c11c18658cd2c8652486185f9699b85cc9267858526c38526d61d84a8da91848867108413139583ae8a6883a9e20c82a9e71882a0c47781f5fb9981f5bb9481d31ef281b7206481b5ea30818236e9816c7fce80e036e17ffc05717eaf80b17e6a4bf27d9b06fd7d7ed5b67cbab74b7c97698c7beb75bb7b8757c97b82dc197ae543a07aba1bd27a9a0c2a7a43ce5679cb8c987991098279813c037870c634783cb4f578228dbf779295c3778c096d777c555076f0e206768a6477762c95b376187074760a635c75fafda875bf53f675b9023275abf5bf755fd3a3755ebce67534d7f8751a145d747d21b97441a4057422d18773fe93d873e46c11731a041b730a8c2572b4e66172aebaa9729ee8fb72480e6671afaec571550f5770de27c170ddae9070d4ed7870c21058709b72697000ea636fc12d696f5ab1fe6edffda96ed3adae6eac1d896e8279636e779c496e64bb6a6e3d3fdc6debbbe76ddf074b6d8ad8146d7814416c61c7246c5d38ef6b64a3a66b3c9c996b3aea886a7276606a5080956a2417e76a0eeea56a0cefb869d51fa169cbae29697bee56691f187668756f6768622ad267e363bb6768bc2467365c0e6725f88666d2b9d166b4910b65ec8bc965cd8e9665a6de36658e9fca648ef9fe63f0f1e063ee447063e824036376e196635ae8c66327b3ff62e9948762b66c796261b708621676b661efe45161e00fcf61cad6c660ae23765fd039125fa382f25f7020445f509b465eff5e945e61b5165e5aa5545e4deb6b5e4b8a295df4d3615da93bc25d15abd75d133a685cf8856c5cb122aa5c5c15165c3b3de95c383da45be1ddc05a781a175a6f18105a2beb655a0eb1a759a0902b5965ea4f58b2a42358ab7b715835f35957c1b16757a88bc1575eca195710022556dd80ae564b727b56303d985614f680556d06495513e9cb550d9807548de4b65471d9e2544bc5a45421cd86540ee5b053877840537a4fbc5377675c5325efd45302634752fd056a52e06fd152903f7e528af52c52151c3251f4b174519ca43b50952e0550755d2b4f6158be4f3cb7644f2afbc04f0cfb9e4ec8e1fb4eaf47d34e42c60f4d91d5b14d517aaf4d443c474d1b2c8c4cdf6de94cd3c3b74cccaa164cc294214caac2244c45b3b64c44775d4bf49a134be362084b58f0c94ab247074a7b2bf94a5925c14a309ee14a25ad9049c70c35497f7150493425df490e412648fee26048ddda9f48b1e4fa48af09e247c5c618478e606d470e257246860def466da3ae46539d3d45d77f7045cdb650458f4abe456a61c74560618544d4db2f449be9ab445d2ba744557bd0441fadc8439bda11437082c6430e2cd642d7b7e342b920544258090341ac0bde417c0a56417807a94164c314414f86e94128578b40f65f8340f5c1fd40d49eb940606d16404fce20401144863fe4bc213fd9be2b3fcec4e23f91bc263ed9873d3eca3df03e5296243dfb6f613dab1ea03da281403d4432cd3d2a96b83ceeb5fe3c9e5c5d3c6a41ac3c501e9e3c05b87f3bec2cc93b9543423a9c03613a46e66a3a1c4bf43a0e4e7b39c5de5039c3ade538f52600382554bf3818f1c537fca15937e61e3937977d56370908d436f76ba33655234a361ef2f33611a58b360a207a35d603cd355e94a8352f4d7a34ed855d349452d23477139434529ddc3410fd5133e27a8b33946890332e83a7331d6a0e32c702b732c6137c327a85a93149474931388b9b31111d9b30aad4bc306ab2ce300efd2a2fe9c3da2f764a8a2f6034792ecbf1c72ebf08922e6191732e16820d2e009c322dd400b62db5eafd2d94d9e72d46d1ef2c98d21c2c39fc872b88cef62b6a82b72b3cd4362ab867882ab73c582a4527fb2a06dcdc2a000de929d073d729bbc6b729ac3d6e29193e6f2917831828eac91f2862d6fb282641b927c7bd75277b06a3264937862647a8002641e7be25cf4258258ab35d24c27dfa24b481f823aa11a5238a6367235a658b2350507422ffbd2922a12ff3222f4373222c4db82206088c216d97e32160d29f215bc8ea2150e95f2102188320d39b9620cc9d7e20b958e920b4ea02204a57d2202d1e241ffa701c1f7d269d1ee8f2cd1e9f8a9a1e7855ec1e43f81c1e3a60621de5cde11db40f811d8e42501d137b3a1c5044101b83b95f1b40c29e1b0a580f1a2dd0b419e8d43419dae9081952666219413892193c7c1c1935a492189454681884919c182b35bb17db4e9a179d882a170f0a6816a2b840164c01781649d189162da518161ff13215e85a7f157388c81526c7b4149d27e2149114dc1483e34f13fd63a213ba0c3813336717130af86a12b99eee12b8771c12b432621283197c1211e46c11f5f7ae1193ebe01179c4e3112221c210f61be510c86638108e2e87108d2170107ea2260fe1f8fe0fbf48a30f9e378d0f97e5c90f940ee50f57bb8c0efc27a40ec44c580eb35ef10e700f4c0e01b51e0da846310d96eb140d6b17e20cdffd4c0c8c33bb0c0d3d0d0bb5a6690b629b300a7fccda0a30f34b0a21b92609ffe34909d11b1b09b5498209a801e0096fcbda093d9fa208fef3a607dbc87107d89ffe07ce8a0907969a61076c56c00756f7d8074d642a06c6aa9606b00cf90641a34305fbfeec05f1142a053c94c90523d82d04aa8d99048b67380456bd37040f663203baffca03b65d24036a0d65033a2bdf02dda17802bdb247021a1b5a01fa23c501ac87040127febd00d81e3200822ccf
  | 6 => 0xffc77aadffb4c32effb3556eff95e2a2ff95c4aaff954e8cff751854ff53e72cff46dab9ff2913e2fecfbcf2feb4f957fe4851bafe1806b3fe0b4946fe0b415cfdbaf646fdaf9627fd9978d2fd606d0bfd273ce0fd09b192fcfc0150fce6eed0fcb164b6fca5711ffc586bf1fc4fcb5bfc3def56fc39cdf5fbe2f360fbbb16b5fbb65c7afb91f6d9fb83f5b6fb7d269cfb621092fb494f1efb36f026fae4e61cfacd2f03fa91d8c2fa8722d9fa790cbbfa78938afa365763f9afbce1f987e9d6f97466a0f9622377f95c1263f95c0193f943c717f93a0c13f9340b9ef911ce21f8f596f8f8ed6450f8ec9571f8c593c1f8b759def8a6fc32f87ae2a3f86e92a8f81d5e5df8199586f7f52d99f7e8ea38f7d824d6f799e7bcf7952bbff786a0e1f74fd144f725bd0ef71dfa3ff70636f5f6d02e37f6a0ebaff694d7f6f67bb525f6605fadf6341112f6211a69f5f81de9f5cb67cef5c681bcf57e1501f574b962f4ff88a0f4d5cf82f48fe6e2f46b6efef40d5b5af404423bf3eb658ff3befce1f316d350f301567af2e0b96bf2a62f50f2a59e75f27d687bf27c1d1cf263b59cf25e6d7af248c3a0f2179453f20bf327f1db80aaf1c980f0f1bb8915f174ae38f1408602f12f2829f103a11ef0987101f07b5289f0676fdff05cb7c8eff84155efebd828ef934a12ef8770c3ef7d1a80ef534277ef41c330ef073c44eee06358eebaee3beeac515ceea2c982ee29def8ee000bfeede33cabedc34c3eed95eed9ed8bd6daed89296aed867b8ced8308fded66c507ed5a9898ed566c69ed486672ed47154aed382ea6ed26a7bbeceb80e4ecd5dd53ec98429dec6593e2ec532aabebb15bb0ebb078a1eb938217eb823aeceb7af4c9eb7824f7ead40ce1eaa7f7dcea91cc25ea90f98dea908658ea851af8ea5970aaea490870ea3628c6ea2edc66ea1c75e7e9f23702e9d39ea2e99685d3e98bb924e9856934e9737d97e96b1e0ce915145de9134774e8f39abee8eb8040e8e62fb7e8e2f939e8bc19c6e8ac9f92e89a438ee88828dce851314ce84cd29be8350226e8239fafe8157813e7fc9a10e7f58a4ee7e8496ee7d8573de787f3bae7649ab8e7514929e72d35cee7231fd9e708c0e1e703f43be6cc7f23e6ca2537e6c09189e6b090d1e6ae1f62e6ac878ee6936a66e685151de663dd75e652c3aae64c07a4e62644d1e5f6fa10e5d622e3e5caf6f9e5b04885e5a63ed4e5850d5ce57cc2bae57c0c89e55a9a1fe51045c4e50126bde497058ce4912a99e48e9d9ee433a623e4201934e412ff11e409fd0ae3dffd08e3dc8445e3d5c213e3cbbff0e3bba133e3a996a1e3a93936e328dc4ee3134db8e30f959ae300cf49e26527f0e24d891de246606be230dfa6e21230f5e202da9be1fee08fe1b17a90e1aa5a12e18e23f4e1861f05e1770beee16eb12ae15c9661e1470bf8e13e297fe0f9af13e0cf0dbce0995f44e07865a8e06be72ce037fc1fdff55a2edfe65775dfd90e7adfabf059df697895df333b21df1a9780df07eb43df055ef6deaa216bdea87d01de82ede3de7bbd58de6b9ae8de60db5fde141d97dde6aa9eddde9f97dda9caaadd7fcec6dd7c1087dd6908d0dd19ac0cdd1534b6dd124c56dcfda580dcf512eddcc900f4dcc0d4cedc9ec72adc9d4841dc97ea64dc7b54cbdc6525dadc3f0283dc2b2478dc29375adc25da26dc1b94e4dc103695dc07ab0adbec666edbcc54c9dbb0012cdb8f966edb59689fdb56eb3bdb378935dafb98bedae04549dab059d8da7f78a3da70b7b9da34693dda3012ffda2fab98d9f912fcd99697b5d94ef967d93a4468d92ac9a8d929d7a0d8fc7740d8c5e0bad8b6b94cd8985cecd89369ced87b630bd869a37ed867f027d863c6f5d8597aafd853e496d84a2ccdd81a2996d75c179cd75092ecd74ae806d73ec53dd72cbaabd6f25201d6ec5fa9d6df2141d6d4b90ed6d357cbd6b61186d6a0e427d67a52e3d66ea8b1d66b2f71d66495f0d65fc619d6509366d645a71ed624c40cd61571bfd5e96dcbd5e84bfad5e21ab4d5e098b0d5df5c57d57e4702d578cb5cd5788fa6d575b03ed5315b8ad5003662d4ebfb8ed4be9dacd4b8f2c6d4a77222d493fa7cd44d2c01d41610f3d40eeee7d3f7c2ced3f40abbd3e77e5ed3e47cb7d3d4552fd3d21848d3cb83dbd3c0928ad361f12fd31a564ad31228ead2e69a66d2cf0ad9d2a92620d299c75ad278bf99d2518b36d24cc9f4d249eedcd23ca455d22477abd20f9931d1d2fae4d1bdf36ad1b1d347d160ab12d15be9add15850b3d130167fd11e16c5d0b8f2a8d082f6c0d020f2e9d00888a8cfd9ff94cfcfe85ecfa53783cf8c0a69cf606592cf2f6420cf1410abcf0546c1ced51251ce8ec40bce769ce4ce6fc029ce4a34e8ce473c67cdf810a1cdf060cacdba92c2cd7df5c6cd749968cd37d9a8cd36bf0bcd0b67c0ccea84aecce4a972ccdb1161ccd74019ccaf2e6dcc9be9d8cc9bab1fcc73fb74cc6b7bd3cc4a6abdcc3f866ccc39dd56cc345fc3cc25d38dcc1b80f6cc05343ecbf2edfdcba836b7cb845e4ecb7eb368cb67e026cb45e0cdcb37cba5cb12eca3cb0b6074caffa80ecae817eccad4af89cac33c85ca91447dca90a6f7ca77467aca6f83b3ca5ae6dbca38564cca1ed5b9ca064098c9ac5b08c9a7e816c97fa11bc974a325c969a9dcc91f944ac8f8d448c8be1785c8b0cf46c8912d7ec8880a72c873f457c86522eac84df65fc81676b5c7f5659fc7ed7b1ec7a561c4c7856a2fc767a0c1c75ea9cec72e1df1c723538dc70f6a95c70a8463c6df17c7c6cd6868c6899af8c67d4e4bc655c7e1c62114f8c60526a6c5fa1009c5eb0398c5a4d329c5a09d79c58711c3c540d8edc530283cc524ba3cc511b991c4f25efac4f099f3c4a13acfc48db9cfc484d32ec464db99c41b8e9bc4032b08c3ec3059c3e61a1bc3e1cb64c360c34ac35e92dfc3530c68c34dd07bc3478725c32a57e8c2ada8a4c2845054c27f973ac27615d9c26cbf88c269e8a8c228492dc215dfb6c1cfd5eec1c039b9c1978653c156c0c9c0cba1c3c0bb9962c06da8b8c05a6423c0541383c02fce10c01ecf29bfccbd79bfc790a6bfc3303bbfb9d7edbfae25eabf8ad7a4bf8a831cbf726676bf36d08bbef979a2bea11174bea100acbe90d856be886a57be7a94adbe7956c1be65aa6bbe4be08fbe11f88ebdf5c414bded7167bdbb7a56bd5e2d56bd57ebb2bd4f569cbd0e5867bd01bbabbcc968a1bcb84f08bcab1f45bcab08a0bc6fb25fbc69a057bc669444bc60f876bc4dcc7dbc2b7490bc1d96c9bc156aa3bbdd2fd3bbd521e0bbcdde84bb075c54baf93684bae42c43bae1cdd8bad37095bacc3816ba45b9b6b9b5d5bbb9a9e224b9a43902b98e14b0b988ff12b9889639b984a8d4b95445acb94da8d1b9255af0b8fb1973b8dcb571b8a38f3cb89e650ab8770bf7b85e0759b859ed8cb839e3e9b833788cb822d8b2b81d2dccb817b53cb8149b39b807f738b7fc766db7ecf2c1b7e7ffa3b7bd5a9eb7b16707b79b812cb77329edb76ee5b0b72fbee1b729eda9b6fc1f70b6e1b6e9b6c2506cb69cdee6b64ad56cb633b716b6012074b5ddb2d5b5c6d4b3b592d052b565a030b51b8690b50567b1b4d7b930b4bf153db486c8d3b4522152b44ec5cdb4495fecb43c1307b3e00cf5b3b2f21ab3a1c1d6b39af2e3b3869ecfb37d7fecb376e333b36b58d1b356abb1b346a5b2b33c1433b2f805e3b2f607a1b2793862b1fdbbf5b1a9a5c5b191f8b8b1913a2ab162a26fb1449267b141bf5db12c62d2b115eb9db106691cb0eaae17b0defb89b0c5082eb07296f7b0641261afe41c80afe28cfaafdb98fdafd78c95afa0bad3af6a2752af578123af34b9ddaf2bea38af259857af1cbcceaef1a094aeef464faedd151caec82c3aae587618ae4f66f2ae499fbbae0395b7add9454aadcb32b9adc1e012ad88110ead866de1ad6c07a5ad6b072dad44f69fad303938ad25a022ad0c231cac9640e9ac8bd384ac5d510fac26b346ac0861caabca286daba0ed86ab958e22ab7016cbab4c8975aafccc8caaf60fb2aa9cfd7daa678278aa543de3aa4fcefcaa44fd37a9f49a9da9e53ccca9cbdc4fa980d7dda92131d9a8e126d3a8d09b04a883d7c7a86f6667a8680d49a83a6f94a8373741a82d25f1a8255cb0a8133ae6a7dedd16a7d5455ca74ef47ba7408904a73801eea729d303a7191a6aa6f9f799a6bf383da60c88aea602f500a5e45697a5421eaea52b187ea5286bcfa51b474fa51afdc1a5145e34a50fe86ba4fdd959a4f968fea4dba798a4c4e367a4898d26a481acc6a47c84c4a46dd221a4633ceda406d16da3f6c910a3d96903a3d05792a3cb7b2ca383b92ea35d2734a35ab09fa32311b1a3216dfba2ed4b5ca2d76116a2ce226ca2cd7756a2ca0d9ca27b7eb1a22f3962a1e14cf2a1caabaea1b78390a1b61e9fa1adefe2a1763394a173431da16a758ba14e56c3a1386d24a136d550a126893da0a9ef62a0880271a075e26ba0358651a00d1ca59fe6e6729f9a93869f8463e59f833f799f37bda59f21534e9f0e6dc29ee0d6689ee07ec99eb47ceb9e7ff0969e79aed19e45eef59e30731c9e2bf9d69dec84e29ddce49d9dc1ec1a9d98489c9d4f00599d4a35aa9d1e3dff9d1e26dd9cef75b29ce2172c9cce4c119c5f1dc19c535c169c4a1f679c22654a9c1dfe769b90dca89b800a659b2ff6da9b2ed0da9b1c7a699b0875329ae2b8879ad816d49aca38919abd06bc9a9100df9a8ee2509a7fa7f09a7d1ba39a605a769a5bf2299a36dbcb9a35b0259a2913819a28066a9a268b729a2039ae9a19872099fa8c1199a462c199977fc49992d168997cddf899690c809932cac3992ef3df992bba029909681998f2a08698ce11d8988a0903987c8d08987bdf419874feb8985f31529846219497eb03d997c0f8c897b06132975c8d0d9731d00e9724bc2e9711f0739705fcdc96f85c56969e7b13968d4b7d9638317196368c1a95e9336795d88988958ffc759555497295508b63954dcfb8950e70c9950de0cb94fd802a94fd2b63949fad76944475ad9439d59193fb563d93efd9d893c84d6793c5cea193c1e97a93bc9e209369f39993502e7c934b1d039341070e9322aaae930ab0d4930787ef92ed383092d215c192a477589299d8a0927c7b8992641c569256ddee924975f59238465f92191ac191f5b77c91edc5cc91e4f6a391df4db391df4bbd91c8a4e99176ad6b913547de91317f5b912b31e990cd59b490af11ce909c47299073bb8d906c6876904af1f390269261900cf35d8ffffe008ffde43d8fc4e8ae8fc28dfc8fc18c158fa6511f8f8bf9248f8ba3678f7b881a8f6c9cd08f2d7ccf8f0be2368f03b8b68f032e6f8ef2268e8ee04b178ed779c38ebebd278e993ca98e6eca798e264c328e1e1ed28df1a2318dc938c38d8c985f8d7155008d5764798d55e4c48d04f25f8cd56e698cd510d98cc6a1168c15f5d08be9afb78ba864878b810db28b76c33a8b47a50b8b476bfe8b0bd8008ac2e3b78ac116df8a95147d8a5a36208a1d11c989423c2b89379341892534238904d30387e93beb877a4c608774d270876e199e87397c2f8725f8e187255d1b8721be1c86dae4e886ce410d868aa9508670f37a866c11c18666a5dc85f3afca859d3a65856ea6f2855efd4b8548b0dd851a59a5850d5a9c8496b483847d01a4838b73f6837118d282eac21882b1bd09827603d0826fd9ef82613dbd8241e131821e37fe81f00c1b8183cf37817ce35381185a2680fe2e1c80c5595780ab62ba808f7468808a0316802aeb3b7ffc8fdb7fdc98467fcc23167fbac6d87f61b27a7f0f20f07eef295b7eedc14c7ed64f8c7eb18ea57e967df67e9431e07e7505497e2e36767dce44a67dc525427d9b06fd7d6332627d6112c27cd319f07cc30fb27cab8e047ca471f07c939fc47c91ba137c8fb9707c72bcb27c5e23b17c435e707bc145bc7bbdf8627baa5c9a7b9eb53c7b80f6e67b5a3ad07b55ef857b16b96b7aeb398a7ae74a527aba1bd27a86a2187a70ba4c7a56811f7a4d7dfd79fb7cce79ee0fbb799bdcfb798b71a0796e1cf5796086ba79553673793f0d3078f8f89678dcacc378bda2557896a9237847365b783cb4f57819d88d780025ae77f2910d77e459e477c9948d77c444f077c0e78577b7152d77a567c47762e440775f9143772947a97721608b76f593e676edf16876dc12b076a7e48b768665e37654d5b0764cf22b7634e1137610e0497604b3e375f927da75e0b68f75d32ba375c10dc975b5d6b175ae6b0a75a502487551af9e753d7b7f751372847502253e74fc658174a5213874948c217441a40574345dea742d4ae97428f3047422786774134cd474126afe740ef696740d590c73ee68e973d7f69373c969ab73afa8b273a959af739813a6738fbf877374331a7365e37473631ce5735fbc50732ddcfe732923b4730a8c2572e4d6847287fc607277408372724d65723bb4c97231f2637225f19b72229a62721da3407202c81f71fd77af71afaec571ab73c37133e388712f0085710a599070d00f6a70be04d8706a79706ff5e0bc6f9be2566f92bebb6f7996276f2ce1e36f21d9466f197e836ef40cfd6e9294b76e80683f6e697fed6e584e8b6e3e1a2a6e34e0ec6e2c0f986e0ada216dc661f56d9976da6d8a6b586d7ae2076d72b4a76d695aa76ce7a0e76cd5603f6ccec2e26cca74856caa7a996c6e98576c4db5456c305b3d6c1b87ec6c125f046bda05be6bd933266b90b6de6b73884d6b4cb8976b48eedc6b3538366b197e656b09d5bc6ae78ee56ae3e8706ae1e3ff6aa64a146a61da576a37e02069f4751469ea94f569dd294269d0627569d0163569cb539969c5e57a69b6e17969b637fa6983aa06697e27986978aad669282652691fa2e06912043b690f8b9f6906955b68c09f8968847b7968756f676855807b684925386839053767f4c1276788f5ad6765f529675f0417673dd1c06713f9866706fb0a66b4910b66ace36e66abb05166a5211666587f5d6601de5b65df3f2565cbfa9065cb278365ba098b65accb2365980e8f65871a4e65775c78654bd3526534556e6512cf236503dacc64fb1fd564f1d03a64de8ba564b70792646f307964562a116432826e63f72c2d63d52ee263ad618963a5a064633932436326fafd631f29e7631ad5e362f293ab62c5aea7628a1e7562692ad8625aea6361b804f66184455b616ed8a06150f9d4614ab96060f8eaee60f5d8b160e6303360cd929660c76d6860a73d036075baf660674721605364456041fe37602bf0e0601807d25ff829355fe46f055fd0d94f5fc3f6f15f95830e5f83b6c05f65f55a5f59fed35f5125b05f509b465f1da13d5ea425995ea060f05e8faf165e66f5ae5e63b6c55e4257215e3284fc5e1a56eb5db8d8ea5d55de4b5ce022f75cae7ed65c54f9705c4df7275bf4c34d5bcf1d385bc972265ba08fbc5b697eef5b5ea31f5b4d79045b0f87c95ad431885ad362f55a5261555a3fcf5f5a0eb1a759fef2e559ee0e4959e0968559c20b6759b0195659a1b4485968eee959629d255937efbe5928b69d58f6e9fb58f2927f58802db35877ad8a58564fd15834994257cc6c7a5795bb23576cfda55768110f576429b5571e24165718dac5570bab0256bde9d756ae583a56a84c385675f660566712da560a582755d72b91559fc317556d0649556c7a8b5547547e552cb6505513e9cb550d980754ee823954d1ea4a54ca3b8e54b2542c54a6457354933b8b547af7845440ac2d543ae9c7543977a754384e935408be9053fcacad53ea6e3c53e921f653818b7c5377675c535e70395335832f53258b7f53044cf152f6f9c152e07eb052d449ba52ba794952a8be62528ea216527db9895266505e5213a78851f849d951e6dacf51b15bb451a67fcd51a25530519c3e355199416551904a9e517949d05121af34511a6911511821f750f5294f50a38def504bdbed50306dd5502140af4fee3ec74fe042df4fd6dee64fbf0f454fb2e8864fa2d4804f074c254ee754904ed35f9a4eaf47d34e4504a34e32be474e16a6bc4de72a8c4de3e4b84de10bd64dcbd7174db68ad94d91d5b14d517aaf4d443c474d31f8084d2510a94ceb41a54cccaa164c7d692f4c52f2ab4c4bfbd64c19029d4c0150294bc553944bc32e2c4bbf95a04ba24b1a4b66f4d94b4e1aba4b1d1f4f4addee994ab247074aafba0c4a8ecf0c4a69829c4a5c4c304a3c24ba4a3679d449ee5f0749cab30f499867bd498c75f5496a3d28495b157b49490ae9493c2534493205004910c57348a6e36748642174485809d848547ba348049c3847d296fe47ac1c5a477f10cd477aa555476c460047694e91473ba14b4725934d47009fbc46c5497b46a00fc0469d6d49469ca0aa468d74cb468d039a467f10e9467a1de94643e87a463062964611c6204601794345d8663d45cd0cc745b566f945b23b7d45ad15324599d09d452907b145056e41450160f844d313a644b9c7b444b2838044b015f744a75f8b44a6cc784447f149443f1e6e440b780944004fa743cd94cd43c4c375435c643b434f904e4326083342fbc2e542c999ed42864248426f6bb842488d5d423153034213db5c41cb30b441b4dc8c41af8038417aea8d417807a9416a4e9641285edc40f0f39e40bf46ca40b9a9a840b30159405abd9d4050826a402abda540213a523fb507cd3f4652363f429daa3f256f243f2102453f074f663f04cac23eea18e33ea5a8613e675d2a3e562d943e4644aa3e37d1343e2c06e93e2979b63e18b3033de9a1153de444eb3dbf48c43dbe8d2a3db99dde3db69c5b3d65d0623d4dd7193d3c0acb3d0f99ff3d0051923cfb8be43ccc2ef33cbf493e3c8fc51f3c6a41ac3c68b3273c376c4e3c13b3213c0e1cf93c05b87f3c040a383be7457e3bc438543bb0c6953b8d0e2b3b8c312d3b88e2133b800cf83b1524863afdc95f3af578993ae5eb723ad138ab3a825f1c3a66e6083a5a058c3a523d8c3a45149a39eca04939ec003c39ebc8d539dc1a7739c3ade53983f0ff39352c5a388c8593384dabb0381e104c38113ac337df0fd837c90bcd37af0d793763913036fd0a7436e04a8636bd8b0d36aae68a3682f107365aa854362ed4e0362902fe35e11ee635bba8af35a7fcf0357f4583356f5ca6356df398356d99243511d560348f066e34844dcc344e5546343ec8f8340e65d03407c8f533fc024233bef30833a3aad0339784e9338f7f9c335daf60333fa5513301891d32d973c332d1841d32b6969132a8932e32991d383289f8f6326c1399326b872b326b80033257832d3253e24f324ea2b5324b8f96323b1f673239cb7b31fe229031f70ebd31abae4d317c70903158e813314546dc311fc62e3110b3a530edd73a30db6e0330d73fed30b260eb305fd3833049bf24301a225f2fe9c3da2f7be1f52f6d25472f136c522efa1b172edf19e52eb255c02e9a614e2e6f12cd2e6191732e5be1fa2e52f1f22e51a7762e16820d2ddfbffd2db5afe62d6b3c912d3fa4a92d2ddf4a2d2210c42d124a222cfa645d2c98d21c2c8bb3a52c79a67e2c4d24a52c4506252c3fd77a2c35c1852bde56f32bcacfb42bc089402bbe314a2bafd3642ba49aee2b735a782b6473212b48d4e12b4399f02b4011c12b24fc5b2b1415e82af152d42a91bc9d2a91acb92a2447762a14b01c2a14a1342a06dcdc2a044fe12a044ac629eb187e29def42d29b8ee3229a3cc452988b154297d97f12951b1ca291f48e428fe072728f29eb428e29c4d28cb683028bf2eae28a56cc22894789c288552dd28454e33284231322822374628052fc927fd026927e1562727da531c27d06d5727c8c7f027bc9080276fb30f275e4590275b888a2734c85b272f427127272cd32712a3a626b922fe269cacc6268a4339268152d6266b160b265033782641a2972628222a2602835c25e1996f25d58b7525d3a6be25cf4258257be3ee2529f7642521a29c250e5e0724f6daed24c22de22498edea247d9d86245a9c2a2459f30a24265eaa23e8b6a123cce32e233264c32312e54722fc93d722bfc4f8226ce265222c4db821dad81d21bd0b11219e47482194696a2185e8d8212b269b2122c83020e1573720cc9d7e20b958e920698ce7205f8b3a20412eda203fd82f202609091ffcca881fc2fb841f9d90561f95c7bc1f77ee271f74b2371f28735a1f241d1c1ef7d5da1eed1d191ea1485b1e4303841e3d6b541dcd95fa1dbe40921da7f65d1d8c67091d8773eb1d50db4f1d4ffc691d1e822c1cfff78e1cc961f11cc843fe1ca8baf51ca26cee1c1388c71be45af41bd32b5e1bb1e6b61b99dd981b8d4ea51b550e9a1b40c29e1ad407aa1ab6873b1aaa50dd1aa106961a51a1b21a2a3e9419f2f7ca19db737219ba13ce1964bd79194bb9f81941361e18eaa72318e3808918db887b18ce3cca18cca4e318c8f8b918c6e8b3185a2a0c18094e7f17ee71dc17b2904c17a681f3179bb9c7178ae98017673f461733a5ad1730ae7216f1abf616d81e9a16b206b216a616a916880052168778ed16709094164c0178163421c01633118915f0066f15b30d5f1597576c157700dd155dfc271528656515090ce214e2268e14e0ab9614c8b0d314c15f791493569c14447d0d14144dc113d3928913c726bc138cc915138c239b137a000a136aa7011348297312f9d83e12e01cfb12d27840129097721283197c1266f345121e5d3911edb30d11cc109711cbf89d11c01d0011ab22ba11a328871199b66c1195f8c411916fdb116ad0e0114ba492112f029f112226de1100442210bca31b10ad7de8109c40d4108d21701069c940103eb442101e02201006f6c00ff3b22b0fed2d600fbf48a30fb15fab0f9297f80f8a72070f6b50970f5129880f2cb2960f24531b0f204c250f200bc20f192d7a0eff7a9b0ec1bb1c0ec1399e0e736fb80e6c8ad10e43bf900e3235f60e234c0f0dc9e6e60dc3a8a20d6b17e20d44c70b0d3436000d2918610d08074b0cf87cc70cf1067d0cc5d7270c996be10c7620b10c44cc170c2da51c0bd1e9c80b6e827b0b6e03f10b47d24e0b3c63bd0b1d1be80b0847680af2df5c0aca8cc60ab6c9b70a98dd460a7b1be00a7992300a5f113d09e42b710996f16a09872ae90978dd4b0971a2520966be620966545808c074c108b323730871784e081c64220800d1b107fa029707f00d5307d89ffe076a1ff60757f1be073aead90735ebfc0709e9d306f535a9064621db0644c0db062c98dc062a51f606212e33060ab6da0606044f05f1429b05ef0a6d05deee1c05cb1a9505c53b3d05426fbc0523d82d04f8a47004e7a85a04de02c404c6727c04c0c79604acd3ea0480289f04670b63045500d10434f1290430a1f2041fa9a4041e55f20416c3b703f9f6a203e9fe5d03deb35503c668b703c192d203be3d69036671970361606203492409031c21020310922002ee6f360255dfcd024c0d8402145d5701da2e0301d799f401bd72be018aed7e017935f0014f973d0146ccac0131d100012b7f3c0124d1df011f7ead00f028fb00e84af900e63c3500cf6b2200a9ec13008bc7050064fee4003762f400254976
  | 7 => 0xffe7d725ff940cd4ff7b9b89fed86079feae577efe9ba0b9fdc82fe3fdae31cefda83e06fd78d4a0fd32f8a0fcff9468fcfe01dffcfaa14afca5711ffc7fbb7efc22e15afc12257dfbbd7f5cfb9dad19fb985ca9fb053bc0facec882faa53e8afa5627f2f990c5b6f936c750f8c7c6ddf8c4f46bf8bcbe40f8b4637df84eb5daf81b4d39f80464e7f7f33385f7d8ff24f7cfc5e6f784dc09f7345bd4f729eb56f70d99a1f6a3dbd1f5fe8e79f5e89a3ff5cb4037f5b66ce6f5741820f56f06e4f5157d90f4b4635ff4a4bab6f47ecd6af446b263f3d2c51af36b476ff36afb2ff3663893f360ca74f3511cf4f3138fd0f2e0b96bf2ace935f2aa7099f25b8483f21f6073f1cafc62f17c22d3f0d8b6baf046954bf00f6e33ef9cc355ef7a241fef54ee85ef32f389eee5feabeede7df6ee9ebfc6ee9604cfee51ec8cee2b1e4cedf10f0bedcd6768ecb5baddec8d78a5ec0c9940eb823aeceb52e9f0eb080013eb018caceaebdeceeada87bdea90f98dea90bdabea4221fdea0c0aa5ea022c1be9930e2fe97f53ffe96bbe49e95edbebe8ec0aaae810a651e801daa8e7fe9bbfe753bde4e72d35cee6f0c345e6dd4d55e6ac878ee67b07f1e5efde6ae58fa847e5645720e53b74b6e51045c4e4e85dfee4aa6cc3e497058ce3bba133e3a996a1e37b7b7fe33c9942e2c39b97e26527f0e22b4b8be2129284e195eb23e107e29fe0ff0eafe0fe0e7de0b90910e0a68ffce092ac0ce058ced1e0493d34e001f7d4dfa53d21df07eb43dec79b4adea87d01de6976c6de15dc7eddd45ca1dda3a38add9791a7dd5783abdd1c7076dd0bbe6adced620adccd6a75dc7b63aadc6f2eb4dc2c5013dc298710dc189e83dc013558db3d3a2ada900e49da79c92ada3e72e9d9cb52cfd9cab55cd98923c1d971c3e0d90b1d68d8b6b94cd8985cecd85c376dd84a2ccdd83981d5d81a2996d7dfe99dd7cda341d7820f86d77ec9b2d72cbaabd6ec5fa9d6bff5a3d671b1ded624c40cd5e96dcbd5b3e797d575b03ed5731be3d53d3014d478d393d44d2c01d429b406d4046796d3e47cb7d3d709b4d3d15eced3894401d3334cb7d3275aefd2f5fa75d241c861d1ff066ed1f2eed2d1c42a5ed1470154d13f89ccd11e16c5d1158a4fd104338bd0f0b03dd0d68645d0c07847d09b84b6d03af4bad027e894d019f5e3d01502e3cff40727cfdecd74cfcfe85ecfacab1aceac5403cea255e7cea0533bce54acaecda65d03cd033cccccf74935ccea84aeccaf2e6dcc9bab1fcc96a7dfcc0a50b2cbe37257cbcb8edecb6615aecb4fc186cb12eca3cac343d6ca8bd898ca761a16c9a9562ac98fa34bc94fecc7c8c0541ec8bbe73fc8b9e0b7c89fafbcc8024224c7d2b62ec7c45eb0c788a577c700b55cc6ab2362c6aa7ef9c69b368cc64aed3fc62114f8c61f72fcc60526a6c5ae981bc5a09d79c5822a78c55f1d4ec54bab8fc5271627c4ef39edc4b00980c498ae59c4905d93c484d32ec480d06cc4745421c46c1da5c464db99c41d4416c401cb02c3ed2286c3dff994c386e536c35e92dfc31ed5f9c2d01154c1e462dac1855e59c149f273c0cba1c3c0b156e3c097ef6ec0729be7c0608219c0587007c02fce10bff58d4ebfc9b9dabfc3e7f8bf568da9bf5380bdbf2aba62bf08d892bde93a40bdde0430bda2adefbd3e8fcabcf8945abcdc3634bc900ed7bc7458bdbc437828bc41f7dfbc24ddf0bc1d96c9bc06f893bbd60461bb5f93d2baf3cd0dba7224e7b9e4a41eb9a63991b988ff12b984a8d4b980252ab94da8d1b8a38f3cb8354648b809f7c7b7f6c6f4b7ecf2c1b7ec8c70b7e7ffa3b7b16707b7911951b6da89a3b6bcf5beb6ad2f1cb646852fb633b716b6148b78b5e8099fb5e63f48b55b6e3ab5591644b4de7eeab4bfe155b4aefae2b42ca197b42c91b3b3dc9386b3a1c1d6b39f2fc0b379d927b353d32cb3478293b33c1433b2ec96c4b285564eb27d8147b25a13a8b24051bcb22037d7b1e0332db197e763b1913a2ab16b5251b157757ab10a9809b106691caff954a6afd78c95af9d6856af7c7e69af70706faf6e8bb8af6a2752af51d1aaaf16c8e8aec4dc5eaebc8796ae5d12dcae20e16dadcb32b9ad67c828acadca41ac9778d1ac5aa9f2ac07c75fab75bd17ab57f00bab4efcb7aafccc8caac60b95aa678278aa543de3a9cbdc4fa997af82a9772c37a94e6e1ca912d321a8c35854a83c2d55a82e6e21a7e31e5da7567b84a7274c03a6f9f799a69adc88a66328f8a6439fefa61fb0cca5ae6dc1a4f968fea4dba798a4bd0ffaa46eeca4a463c757a4422a2ea3ec86aca3dd8ed0a3d96903a376586ca2ffa273a26921c4a1caabaea1a43379a1533466a14d7546a123d624a1022440a0cb936ca07f2cf0a04cebaca040fba3a022e54c9fd50f839f8aeb699f8463e59f4df2599f21534e9e5c44739ce30e6d9c94bd389c1e4ca99c1dfe769b800a659b66f5919b5b01fa9b349b669b30ddbe9b2d69df9ac9e7999a4862e29a28066a99d9993c994c44a59906359198fbc39d98ec0e8298c7979098bf381598bb311f98b41274985c1e9898076fcb975e8d9c975c8d0d9711f0739705fcdc969361c196738a8196145b3c956ccec294e2b74894d748b794a32c62948dc4569414772a93f9f637937f106b9338c63f9331d664931558a09313c245930787ef9301a35c92f9cc3392532c5b91b7491c919bb6ab9194e791910504f090b4ecc190a4cecd90901aa3907996808fe106d58fdfa5d58fc77dd68fbc132d8fa0e9498f9e32278f89ef678f79d3168f65ff8f8f4ec6618edd54b68ebebd278e9f179c8e828d548e01f05d8dcb86ec8db93aec8db1a8b18d76c31b8d5c77cc8d5922638c8954308bf0c4c78b25d2788ae1b1a68ac664368abfb6d98aba63a78a832ff38a6a501c8a44d10d890ffd5388ebb9a188d206c288c3f8e187a62e458755db45874a7b2686fb520a86cb08ee8681d3cf85514179852cdbd8851edab585180b9b84fcf5918496b483847d01a4847aede084681402843810cb84319d6483b6b79883a614aa834aa1e082deac1682b1bd0982877a70827603d082523edd8241e1318207550081b47a85819012988183cf37815841328134ccbb813010be80eab64380c7c1d080ab750180a11bf4806b1336803bd0ae80169a247ffb44ac7ff3ba5a7fdc98467fc70dab7fbbff687f61b27a7f6166bb7f18fa007f0f9e617eef295b7e2acbe17e0653fd7d00a7b97cd6f8ee7c72bcb27c1e99ab7c184d7a7c17021b7bec22b67ba6d8267b9eb53c7b6465ef7aa1f74979f79cc779932654792e2f117917ff7f78cd15a2787e3c137855d33a7847365b77c9948d775e313d7730d3d87721608b7701aa0676e34b7176e1fa4976d313a5768665e3764cf22b760078e17588e8a6755c60cb754b5da0746ef1e07442dcdb742bde8c741ffff773f455a973d10dc5738d1c01736e83a173316ad273269e2373204e33728e7fbd7289e60a72230ddb7203a5ec71c7b9c571be84ae71b05d1271ab73c3718c482571733c3c7133e3887122d8b9709ed93a7082c2ce70676422701ffa1c6feda8a96fc129d06f65dbf86f197e836f16f1886ef57f1e6e9c0bbc6e6ceda96e34e0ec6e31ea8b6e2c0f986dce8b226d7ae2076d72b4a76d70a7126d66a4ef6d5686326d4499286d441e356caa7a996c125f046bd27fee6bad15f46b9dbf9a6b99c58e6b453f116b2908f36b2104046af43b166ad90e7e6a69f2bb6a3444436a06cc2b69d2e11e69045d9468b57c7f681dd2e26816a257680027bd67af029666ed79c466988a7f6663e5f365df3f2565d9e78265c41c5965b679e365a2900965874b6d656b900664f44d9e64f1d03a640b9cb86405e6d863cf83b563cf4e3c63a62ace62d5296762c5aea762519e4b623341eb61f45fae61eec99561b50e9560d9aa3c608d3700606f9e0d606e3cca600614705ffaab185fbfa90b5fb056be5f5125b05f10953d5e86e08d5e63b6c55e4257215e3530e45da9d3e65d92a7cd5d7f61b65d73cb1e5d6f3a2e5cad0de95c817f655bd789545bbf5caa5baa7e305b60b0205b0f4c945ab8fbc45a53d7a75a0eb1a7583e27145718dac5570bab0256d2bea7568569ad5675f660567225185636901e560ee07355c01f8f55b665f555ae6d43552a36d85502c52554d2b0a454a64573546f948854122b7953e921f6534740075342cd1552d64a4952ba79495293b947527db989523c2faa5222ef7152201c5d520ed95651e8db5e51c6e78b51904a9e515a1e32510285c050f98ecd50c902f050aa4f9450643dba4ff750384fbbf9f74f94f5084ee754904edbbdec4ebf9f3b4e9129d84e8d43f94e8b7ef24e3c1fce4e289ece4e1fb82d4de72a8c4de17b134dad3ca24d4d067f4d0ca43e4cc53ce74cb926924c1f35534c1a7c394c10fad84bc32e2c4bb0c4b54ba24b1a4b66f4d94ac211234a3c24ba4a3679d44a088db749f5492249cab30f49b9b428498c75f549490ae94929655e4925681b48d1b58a48642174483bf673483be5ab482bbd55481579ac48143bc047e6c58e47629b5946a93d66464604444645ed9f4601794345e8b17c45c6598f45b87bc845ad1532457006df44a24153447cb2d744671d154392f226437a7442433f1e014323e4114284e1994211f0f641f8ec5841d4c8e841b29a3b41af80384187d7c0410e0eec4097046f3fe5ba6b3f61b9b23f2db5513f256f243eea18e33e59fa3c3de444eb3dd6f8063dd056c03d4dd7193d1864eb3d11c8323cd6f9323b2cddb73b2c1f293adca45c3ac747d139fef76039cd091139a1d72d393b9fd238cf9edc38c6cf37388c85933863113937f35b17379e7ab637742a49375cc511372152e036a7081b363125e83626b883358df59c350afbca349ec4423497b18b3490f4b1340d2a4a33dfe236338f7f9c3366c14e331bbcdc32bc16d832a42056327c0bd2324b8f963202f24831d640be31c80af030edd73a30d2e6ed30ceab9c30c4b80230b3ff693094dc98307945773049bf242fa39b392f7f3b962edd03ad2eb62c4e2eaf43332e98be582e7157db2e5fc8662e5be1fa2e5894c42e1c91c52e1769c32da1b66c2d744e022d6b3c912cda7a4b2cbc52fa2c98d21c2c79a67e2c3fd77a2bbf293a2b7c31f12b6590ad2b44436e2b055a8a2a369e8d2a22e7702a06dcdc2a044fe129d06b5029a9a73829a801a4291f48e428f73b6b28ce42df28bc384d287bbb6728554da6281493d027e0d3f427cb581b278146302777c99c27272cd326e9e55826e51aa926b90bdc262fdd3b25fa02c025e5046625e1996f2521a29c251aef6424cadbd9247d9d8624651d9023fb3f7523f6d72823d09524233f47c022a44d18222f831f21e1069321dad81d2185e8d8215bddc7214b463120f7720c20cc9d7e20bfa12d209341551f8418661f736e871ef02e711ee8b4b71e3a92751dd4ba901dc95af81daafe981d8abed71d6332661d16747c1cbd8fad1ca26cee1c881d2f1c6cfac01c1760881be45af41bb6049d1bb3ffc01b909c7b1b88aacb1b7a32b21b3765b81a8851ea1a683eb31a49f6cd1a3adf7f1a372c281a1771e019c17760199ae2ff1998c93c1955459b1941361e1926886619166d1918f71e6318c861ce18a6c735189e9db5189e136e187b3016183421a81809af7817b903d11733a5ad170c39ff167053681630b87115434986151bf2b11502830614e28a0a12dd212a1218adc011fd265a11c01d0011ae4ccb118420ea117a9f83110fb76f10c0dde010ad7de81006f6c01002e40e10018adb0f8e94c90f7171460ef9e24a0ee395dc0e3199820e17e6a30dc3a8a20d6b17e20d2658f50c4f07b50c10e8cf0c0abeee0b658cd60b33b6a40a99131b0a603e560a4647b9099774da0978dd4b09777d450955abd708fc9779089c18ec086bc8d5082f16df080fea4807fa0297076929a50735ebfc06fbf7c1065df4b106467303060da1b105f908b005f1429b05de436f05b530380545419905426fbc05399a3b0523d82d04b19e6a045500d1042187170416c3b703f1661e0336c1fa02ee3bf60293dd9501b4bd8c0164798c0151fa2c0130387500c42ca80076f7af0042c98a
  | 8 => 0xffe7d725facec882f7cfc5e6f70d99a1e8ec0aaae497058ce3a996a1e0a68ffcd53d3014d3275aefd1ff066ec8c0541ec464db99b9e4a41eb6148b78b3a1c1d6af7c7e69aa678278a3d969039f8463e59a4862e2975e8d9c9705fcdc9194e7918ebebd278db1a8b1742bde8c6e31ea8b6d568632623341eb5fbfa90b5f10953d5d7f61b65ab8fbc4568569ad5636901e4fbbf9f74b66f4d949cab30f45b87bc84323e4114187d7c03b2c1f293366c14e2d744e022b6590ad291f48e4251aef641ca26cee0e3199820c10e8cf09777d4508fc9779060da1b105399a3b
  | 9 => 0x291f48e4
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x53230003363400000063400001c43430002ba1030000163100002a410200021710100010f20300001931200000131200009220300021710300030720300035b20400005532100035e34000005e32100038634000002633200008910200004834300002132100033c2010000922040000f61030000263140000e720400035b2030002171000000c93030002622040000891030000f60000001b13400001fa3400000dc2200000e83400000f61000002a410000008900000009f3410000173400003642010000143400003803400000e72030002622030000891000002a410100001d230
  | 5 => 0x4e82030000dea300006f8f0200008a30400026f34100042a354000182a200001bd20300020f10400058c1000000b9100000045a3200041d31400012b2320000d53410001f03010003f735100003172100023c3500001e510400027e2140001e01030006a420400022a35200031522100015f3300006dd350000168303000179a2100003e35100009e33100057c2050003e931300053e1000007002030003e53430006743230002073530003407100005381010003d02200007d4a200001b52140003d8343000082b400003d632400010fa420004762130001fa35000005320300025d10100007133100019c3230000d930100042e1030003bf3430000b83300003bc33200010562000005d32400038a6130003383500001821040003a131400039b35400048923000013e21200067335000062d3310001751040001c332300016f31200038d313000337240000538b400001bd3530000451010000d62030003d2a30000383332000718a02000661a0100051220400034a2130000233230001aa3520001463010006f8f030001bc30500004820100036733400026323100020fb1000043620400035c3240000da3010004b910100035634200052cb4000012210400009da300001e5a300007002400001fe30400034934300017d32300063b2050006803040003d2103000105a3000026f10100033634300051071300064e2040000b9301000175b4200020834200017d2030001e234000017035000037b3300001583510001043010001051040000a420400007c2030002ca2130001bd22100000532000047b1000000652130003173320000f33010001413120007213500001796240001ce2050003103140000602120001ac22100026bb420001c03400000de1040004dc1000002f432400077031300026f7100002f134300005e2200001173500001203500004cd20400078460300037b3400002e83420001791020000de1000001033500001422240005943500002ce34300034320400022f3040003acb4100015922100026ba320002b310000002421200020e3400006b235000009d1040000363120000e33500002b63430000891040000863120002aa3530002a531400008210400029f33200052121300007130100024a34300080d35000027a60300006a3120000693010003592140002402040000513500007181000001ac2320002823420002803310006a420300018e2300000cb3140002f510200025d61400003f31300003e35200047a7020007c625000026a3420000451040006f810000020fa210000963300000423120000923530001fb22100001830200052535000007f35200018e22100005a33000002c3010002493540002e62050006773030001f920400024535400021821400006735100001431200006435000000f3010004fe34000011c2420000c7221000630a300002263430002253430001c9a4200026b1020002233410000ff2200004b910400005135100021c33200004b3500002193410002a210300003d21300017033000011220400042e60400020634100020333400002e35000032b3200001a83120001f431400000720200008822100001b35200018d2240001872140001e6343000122a1300009db40000182b400001e13430000732410001c0330000122b430004cb320000035303000718b320001c431300044c2040001c13410002d43040001113310005923500001791000001b43420006573130001af3310006572130001a83540003fb6100001203300001a43530004381040001a134300019f33200013e32000019832100017962300018f34300026fb4100018c33200018e32000018a34300018832100018634300008210000052c1000001853430000b9101000089a20000180343000555350000177331000668a2000000d33000016d3430005f42210003e624000048630300016531400010c2400004d43300001643130001613430001603430006543300002d9101000106a2000015b3430000772320006f8e030001543320000e832000014f32400014b34300000230100014734200006823100013c34300013a3430001393230004b97210004ce3500000b9b310002e620400005234100013234200012f3540000772310000b22200002b81020000b9b2100027a6020002b31020000812040000163300006396100002a210100011b35300002323100011633200001520200025d6130004b9a400004fc35000027a1020000fd3130002a2a400000f83320002711030000aa33200026f10200010fb320000f035400073c3500001791030004dc3400000ed3430000ec32300019034000000d313000635350000045b420000e4332000031a020000df3130000dc3140000d8314000107350000031b420000cd3430000cc3240004d43400000c83530000c63310000c53230000c434100000d340000718b020004722010000ba32100036a3040000133300000b9a410000ad34300047ba010000a83540000a734200009f3320001022230003351010000953320006c235300009132400010f10300043f20400008e31200008d34300033510400008c3320000b9a31000088353000031a32000084332000083342000438b310004d43500000793130000763430000723240000703430001e51020001e010100006c34300006334100030e3300002da2400003fb72000005f3420006dc7100002ed30300005c3430001c9101000056343000175a1200067020400044c20300003a203000512203000438a310001796210000b910300046f2020004cd31400002a34300002834200002734300002034300001c34100031b2050000193240007b02030000123210000113240001821020005d71040003432050000033320000003310000891030002b810400017910100063961400004510200026d21300064b61400023230400008210200007f2020000542300002963130001032100002a21040006d2a410002a2100000105a100000311020006d26130000903400000932240000873410000f23120001703400004d73410006863410000b9b01000082a200001e5b4000073c33000042970300027a1040005eb35100031e2050005ad20300064b1010004381000001413200002711040002f03400005db3500005c734100004510300042e1000007c12040000732050004b96030002701000004353400005172150006673310005bd3500004fe74000010f1010001e5a200005621020005d76100000ab22100010510100027335000053eb140001e06010007de3300003d2b210000123300007846040004feb400006053410007de3400001c91000001ce20400078e324000089b4000057e3500001ff2040003d2b310000aa2140004b910000020e220000270a230003d272000071a21400002d21400019a32400031e20300033725000056135000006da010006d21010005502230005101020003e62030006a42050000b910200001b3200001757200003942300002a630500017a3250004593310001132030003722040005b13140002716020001c910400009d1010000103100001903300000682300003fb1010006be331000089102000270a24000271a300001203400002202030001b820400070d3240001f13400006f850000001022000006d10000000b2100001903500003372030000093400003293030006fc3310005d76400006f73240000132100001227300003943230003ec3140004923310000ce340000429b4000007c2040005c73510006df343000175a320006a22300000da3130003123500006cf3430001791040001b820300027a0000004e035000027100000027000000016c1030006b93420004c334100018734000003110000047a10400027aa010006863310006aa3230003351000000c720400042e61300015210400069d35400058cb4100034b3340001d433000033834000004420400059e20300025d710000024320000584251000419215000689332000668a3000033732300049f3500005d0a4000067a3410005ec20400017420400022024000042eb410002c420400015d3500005313410002706010005eb33100058972100053e1010003fb6140002c035000053810000010f10400047a3400005fe10100042e10100010331200003623100010510300070c2040001e56100004291040004353300004de23200009b3240005de22300024f35000027010200007a30400022b20500026b7210004fe1000006323140005101000004dcb400004dc7400002da20300007b2040002a27200001ac2310001ba33000010610000061d34100006e3140000de1020001b82050002663130004616040000392040004c53200005c92040000be3010000903300003fb1020002f73040001da2140002f5b400003b83300001bd2050000b91040007283310005ee3420002b8a200003462500002e620300035b350000045721000169231000340b410001ac2040005d060200010fa020000903500001e735000009d1020004611000003d21020001103500001f83400004c33510000891010005d7a2000028531400004572000021d35100006da21000750b1000007c20500030e2130005b034300008633200006d1030005a33540005a13420000653300003961040001c9a3200002120200026332300072f1000005553120001592050005b52130004dd3500002a72050000152230003232300003a425000044921400073c340000630a200003d43510001ba3400003153200003c93120001d735000023f3310000b63510001763040000b9b410000311030001d32130003ac34100047e2040005533430002d733000010fb0200059b33000034010400047a10000021231300010f000000396b400000d03030006d26100005c820300038535100052421500059330300000423000010500000037e3050003383300001ba35000037f35100057733000047ba3100038e32400052421400040820500046e35100057734000052d32300012e35000042e60300038a61400059b3400000de0000003d210000010c25000007e2040002f51040004a12240003f33230001e0a400000ba3500001227320007753300000772300000c720500016e23000014e23000044c2050000b90000000fa35000032b3520001f123000014c3230004eb34100038a10100021020400037120500010233100045b330000179a200004663210002e023100068e2050004d633100019232300009d0000005d7a30000089a3000019131300010fa3200042420300046834000063910000010731200006da310002bc2040002fd2050000820000002b41040002b310400007e2050004b134200010c2030002372040002ed31300053810300004a20300017032300020fb4100003031200052c10200003b3120003b62040004353500004943420002d83500002d435300048a3430005d7b400000eb3500004883430004c03500000052210004e730300047f34300027010400004321000026f1040002b3b4000010f10000026b1040000cf2040006f8e0200046934300078da010005122050002d335000011c3340000093100002b47100004523540004503410002b4b4100044b3410002a03510000a1330000111323000082a3000001b21200028e35100028c35000044034300004e30300074b35000034b242
  | 6 => 0x2821040000d420400000d6300001516050002fe10000013560300000b6310003902030001586050002353140000e12040000753140000c8b320001e5a2100008da0300018a1010001fea4200000bb3100018aa5000000fe310000feb130002b1b500001f62140001f8a3200027410300024c1020000cf34000018a6040000257320000fe105000281340000229b010000b8b4300022d34300022c34100001da5400022a3240001bca230000951000002b1a4100006334100005d3240001b7a2300009034000016d350000342b500000f710500013e615000015a42000321e0200003a7020000f4b430002203420000ada4100015c2320001eda410000503250003d8e3000000bb41000011a430001bcb130001e421300011d3600000f41050001581000002193340001b7b1300000f72100000da5300000ba4300007c50300004b31500008eb4000010a3400000e83620001b7b4000020f35400011bb400001b0b520000632210000ae6040000af5000000116130002052040000293040000493310000c1b400002043240002772050001dc321000011a4100020135400003f3500000e3b430000b62060001517130000e31010001ee7310000e13010001873040002b1a510001fc34300008db43000030f3000013e1010000afe4000011434100000ba410001ea7320001f73530001621030002bc10000008db500001ed6210000d2b0400021f10200010e35100029f61000014fb410001f43230000363340001f33530001e5605000199b510001ed6050001303500000d2b53000080b21000199a510001ee3310002b110100032d10000015110400035320400014f1010001eb34300032f2040002102050001ea332000282b500001e93130002272130000aff200001e83320001e73530001e634100040510000007cb400000cc105000030f010000aff1000024e2040001182320001e035100003f3300002a31000001a92040000c81050000c11050001de342000361b010000c03010002281000001dc3530001db33200030d32500000fe4200002933100000ff3000000ba510000a54020001313210001d63240001d534300029f1000003f12100001422040000ad6100001d43340001642030000203340000b2b430000c735000039cb4000018a1000001d234300021f1030003421020001b8743000031714000125b410000dc2120000b21020003073040000a5f0400012f3040001b17310002b1a200002921000000af10400012b1020000ae1050001c63410000ad105000199a020002fb7010004312300001281020003b13050001c53230002c83500001c43430003003050001c33540000513300001b8a5000008eb500001ed10100009b3610002b1a50000101305000125101000072312000122103000025b3100000330200000b3230000a4105000030502000165a030000db2400000923610001b834300012bb210001b63420001b534200009e3010000003210001b235400028a1000002ab1000001b133100027220200001733000001b10000018334000019c204000025a310000aea0300011b605000095102000042312000165b530001a93530003271040000c83500000f32320000ccb5100000ff320002cd35000004922100007c40200031f20500008e1050001a334100008ab320001d720500035f71000008d1050001a23640002bc610000041b3100008a1010002751000003fc30400001620300011b10000019f35400013e6300001e4b2000019d3510001ee1040000863300001b110000018a7130001ed60300000ff020000af3400001a6305000394204000080b010000fe1010000262210001ea10400028f2030001bab210000123030000753400000811050001983320002a034000011b70500003ab5000014fb5100008010500019534300000f401000303a3000027c20500010a36000014fa5100007c1040001f33400000aff410000afe300002631000001357230000a5e0300018d3430002fba400000f61030001b01020000ad7100000a623100018b34100018a3130000f41040000b860500021e2040000733230000723010000f110400002a2030000a5f12000228a2100031f204000042212000165a4300021c30200006db32000069b320000aff21000125a0300018433400006d1050001833130000d12210000262040001823510001813420001ee6040000af404000087340000069105000030f4100011d33000017f3240000afe200000293300000633010000c1b50000128b510003c6a3200024433000016d3300001f420400029c210000135a5200011ba3100006230100010c6300003d8f3000017a3140000a5f32000058b430000a5604000426304000122b520001a22050000a54010001753420000f4b500002e4102000055301000125b510000b12150000581010003363300003fe3500001b8101000125a5100011bb510000fb23200009a3040002473200000ef2600003c610000002c205000181213000072231000165a4100016d3410000b8100000015b310001b0104000166a400003c73300002c0a5000016273200004930100000fe4100016f313000110a5000016d36000015b3100000453010001bc6120002b17200000b871300007cf4200007ce200003c12050000d21050002c0b400002023040000b27230000733600000a5f0200011d3400000f17100000d21000000a510000015174300003040000001b60500012ba510000423010001492060001623320000f7100000128a410000f610100003ba410000ae7030002c13300000411050002291000000f7a310001cdb5000022810100015d35400013510000012b1000002c010500007cf3200003ab4300015a3640002e4b4000003b1050001882130000b83130000f11010003fe33000007c40400034261000003a10500003f3400001563530000942210001492050002c43040000adb410001c520300011ba410000f7b5100009022100005870200036620600015134300015033400005c3500000b2104000405a030000c1b3000014b34300017130500000b6240002b13200000301040000b21000002b11040000ad1010001463140000f7a400001443140000f6a410000416120002071000001b1a400000b62040000b2b5100012b7230001ed10000002a3010002be10000013f32300022e2300001b06300000d330100015d21200013122100031f20600013c35200014920400013a31400000f4000001383650001373140000263020000212010001fe1000000251050003ec710000081a4000005860500010b2040000022200000513500004083400001f810000013034100001bb4300000bb5200002571200012c36400009510100039c75000012b32300012a3420000cc62000001b10100033c2040000c810000021f100000041b520000f7a410001233430000aff4000001130100012135400000db4200008170300008a1030001b636000000f10400037771000011d3130001ed10200011c34200041036000000b1020001193240001183540000b2b210001173530001163240000b72140001153230003192210001e41020003c33320002933040000c1a230000801000001c16200001133240000af1000000b02140000581000001123230001113430002821020000fe713000030b410002c436000010f32300010e3520000033010001621040003d8f1000002e321000030f4000010a353000081b420000873600001093540001ea1000000b8a5300005871300021931400012b1010001053410000aea230000305010000a462000001f2020001cd10100012810100000ba0100027c2060001ca1020000242200000f47430001023230001013240001511020001003430002e4703000030f200001251030000ff3210000fe3130000f174300015871300001d61300006d10300020830400012210200020e2060000304040001eea5000011f1030000691030000aeb5300032da420000adb520003d8e200000fa3430000962030002b17100000adb510000c1a500000417120002e4a030000ada5100019b2040000d2a240000f53420000581040000933600002fcb300000f43430000f33640000e3a500000f134300001b7010003f423000000ff400000f03430000ef35300043926000004a20400002e2250000ee332000081b5200008ea2300004c10100001c304000095b2300008da130000ec31300012b1040002b1a4000000f4020000ea3320000602200001281030000f7b3000024a350000095b210001a334000008eb530002933600002fd3040001261020000ec3030000e63210001221040001356210000e535400000f40400011121200036732300001d214000081a130000a5e020000433410000e131200006a2030000d27530000e03430000df35200017430300008db130000ada420000dd313000080a030001df35100015d32000011b7030002362040000dc3430000db35300007cf30000081b53000302a32000080b5300035931400011010400013b2040000d835400003a1040000d63320000c11000000bf20600002820200006d100000426305000031b140000d23530003fe34000003bb410000d03530000cf3410000cd341000228203000069a40000095a530000cb33400001b71300036a1000000c93240000b27430000bf2050000232060000613600000fe10200012620300008ea4000008da430000c43240000c3321000263e3000017910100008da200000bf3420000be35400016d3400002281020000203310002bc6300000bc3150002c0b030000bb3320001286200000662200000b93430000832130000b63420000b5353000263f0100014fa0200000ff210003d8f200000251020000a56030002171020000f41010001c62400000bc30500007ce3200007233100007a214000340a50000080a4300000c3040000bf20400001b104000217104000095b0100003bb5100016810100004cb5200007ca200000d210400009120400000ba210001463040002f72300000151030001356050002e72400000111010003f22300000a33410000a13420002f575000000d10400000f1010001bab3100002024200009d313000130360000031b320000c8b020000adb31000263e4000009a353000099334000041a410000e31050002cf30400007333000003ba0300005332000009435400008ea3000008120300009234200032534100023434000005b3100000903530001ee10000008f34300000fe0100002d204000282a4000008c34100003bb530001e57140002c9a03000081b5000000b231000031a0400008934200003520200005c340000114331000290632000263500000041b410000873530001b63400000863130002eb2040001621000000ad1020001cc2240003ba20400013e6200000853430002c0303000135a210003e02060001b07210001c82140000d210100022862400008435400010e3410001e51030002612040000f663000004ca420001ed10400036d205000031b340000a410300007f35300007e3420000462240001e510200004034100017b30300001231000007a353000069732000025a030003ab304000177323000025a41000078354000135101000031a5300003f36000007635400001da0400009510300021320400006c3040000753230002e723000000fe21000025b53000071342000041a310001273100001c17310002143200002c01000000ef204000129102000168e1200006e3530000b210100003b21300006c31400006b343000290a4300023134000001db24000040343000011a0300006933200000fa02000025b4100003ba4300002a3120001261010000643510000ad10300003834000003c3320001201020003b6b5000000ba0300006134100000b72300005e3430001ba10200011533000017810000004322100011b10300005b33400005a354000011b53000133214000030e2000000fb420003c836000001da32000056353000070340000054342000031a5400005234200005135100006f203000011b510001ba10500004732100000bb2300004e32400012c215000011a510000b2713000228a030003ae36000004b3240002b1b4000006420400007b32100004a3520002c531300009510400027c20300031f20300000ba520000473420000c8b5000004531200015110000001d610000262310000025a4300015032400036a10200008a10400001da3400039c35000043923000001d71000001161200008110200003d354000068324000015a5200003c3640000473410000afb400003163400000f710300007223400013830300000fa3200002021200003734200006e22400014220300000ba5300003432400004c10200005930400003334300003232100002f35100004d30500017872400014023000002d31300002c36400009132300006d10100001936000001b74300006910100019910200015232500002931400002835400002734200019110100017810300014a304000011b0100002431200022862100000bb5100002233100000d742000203000000178101000329362000306b0100036b23000001f34300001e35300035c23000001c35300021d62000001b34300010835000001a32400004c10300001934200001832400029734100012b6130000b860200017331000001733100001634200001432100016671300016b20500001235400001034300010334000011d350000203b2100000e324000321f010001dc34000000d34200000c31400022860400000a33200020363000029e30400014721400000934300013034000031d204000166102000030e010001106040000073430001132050001621020000c81010000893010000a5602000006354000228a430000c11020000e72030000053120001661050003043400000043140000c8b520001517140000251030000023410000853020000d420500015810200000134300000033200006a2020000f410000000f5010001052400001667100000b810200021da4300001d1040000811000000aff300002e4b500002bd6100000933400001581050000f7b500000b8b130000f6b5100014fa320003fe3600001551040000af1010002b1b200002f62030000ed3400000ae102000168502000135604000148a410001fe1010003c83040000151020000b2714000168e1000016b2040003cb6130002653140001c17300000f1b5100003110200020aa3200030210500001110300000f102000106314000020312000168404000203a4300000d1030003682320002f833000038a3310001f52100003e661300000b1030000a510200007321000004632100013e1030001f86150000733310002a22040001b6330000106214000165a1300013e1050002f5720000031a510000f7b410000633230002b1a3000013510500008db03000207a4100000bb210000633130001bc00000004f30100012b103000168e4100000ff3400008e1020000063200001b70000002c910000025934200001b10500022860500008d10200005421000012b10500012910400038bb51000290a5100012210100007cf2000008db530000151040000072210000f7b3100020d3040000c92050001e4a500002291010001261040002076130000111040000df2040002d510500012010500000d1050001d6205000342a4000007c5000001e4a130002db71300012f20400034e31000000b104000081101000169340000030e4100006134000039c1000001e473000011b104000126b40000263f41000306b5100007c10200004e31400011010200016562000010c1030003382400002bda4000007134000007221200000bb0100001e2400002f53500001101050000a5f030000e230400010c1020000317320000422320002bdb320000af4000002bca320000af503000344a2100000b62000022a31500002b203000229a0100036523000004231300028a10100003d2210002bd1050001caa1300027c204000168f43000165613000008204000069b50000233342000041a0200038ea020000b62030000f93500000a550400019971200003430100007323100032f2060000042050001bca4300016850100031924300030ea2100010c1010001cda320001b7a430000ce3150000c43140000983400000a540000016b2060002bc61400004022500039cb300000f4103000328350000063213000165b410000f710400007ce400000f110300001563100003c215000426306000081b10000030a010003e020500029d3610002163030000f41020001c1a4100017900000001b6020000afe340002cd36000029fa5200001d7140001f633000013c30400000b7240002b1b3000000b62100020930300029f6150000a5e410000817210001cd75000014f71200001d6140000e31030002aa1000002d434200039bb01000168000000361a02000158a0200007c5010001796300000afe320001996120000411000000c62040000e310200031821200043f210000367330000079350000041b5100003b1000002ed21300014e20400028bb13000361b520003b6100000165b510000a5e4300016600000015e32100004221300030b33000028b105000007301000321f310000202310000d210300014fa420001686200000311000000b5240000199a410000301000000ae2030002286030000ad7200000cca31000148a510000023230000cc102000229b510000d42060000d2102000030f3100032331000001d6150002bc6150001aa23000015500000030eb210001352030001266030000c810200000a2040001d33140000cc10400004022100017ca3200006db5000037b33200003161400014f00000007ce140000b2724000126a03000179a430000c33300002ca2430003a531300005b3140000c81040001480000002242030000251000003722040002af3520000c11010000b81030001db331000025b5100017871500038e6140000e93120003841010001303300000b210300001d1000000b810500013e0000000ca2040001bc31300030e10100007c4000000b21050000c032100007ce13000158a010002e46030002d5b21000168a320002bc2320000af1030002573620000ae10100001110000000f1000000f93400003563400000a41020001cc2210002cf32300025f33000001833000000b1000000f7b1000000820100013eb300002d51010003883340000a51040000a4104000165a2300006332100006961000003b710000125000000030e210000042010002ca22100000b10100026b34000012571300011f0000000816030001e32320002c910100007ce3000003b71300035fa140000f32150001ae34100004d30400031831200015a205000225312000155a3200008d1030000c022100000ff3100000ba3100008a1020001d8221000306a020002f51000001eda4000008e1040000305030000403210002db101000149203000263e4100008a100000031a0100008d1010002c0703000126a5000010c0000002bd10300008a1050000ae7040000af40300029c2320003653230003d8f400001b810000011f63000023336200006720400020c204000306b5200000ff010000801010001357030003623130001581010002692420002071010000fb2300000811040000a5404000344b2100008010400010cb3000014fa3100030eb510000fe000000126a4000007c101000135a430000ae61400017962000008d1000003f42400002c62050000433250000afe3100010834000010ca4100016c22100012ba4100014333000003b61300000b623000168f41000030e3400006d1020001cda420001e4b3000000fe02000031b0100000f50300006910200002a2120002123620000587140000d1204000126a230000a5e4200021bb320002623410001a522100006d104000027241000120a4300021d10500012573200021b105000263e0100006910400007c10000028bb50000305b500001c1a5100011f7310000313140002cd3300000f7b2100000ff4200033d31400027721200033c35100005810300032833000012561300033932400008e1000000ae100000306a42000030e3200020a1050002d5b53000330312000168f40000058105000179b3200023d2420002d51000001fe35100030b21300007cf100000842020002c9b5300013a2030000afe4100004c10400002f20400002561200028b101000179a320000aff3200000fe340002c53300001e4a20000030f2100020ab41000168f4200039e23000031d3530003283600000a5e1200023c35100011e3120000cca410001a120300005930300007ce120000a5f43000041a320000af5010000411010000b2a500001eeb310000b8a030002cd34000002c20300020aa0100039cb50000023204000199a310001ee1020000b87120000f761000001173200000fe32000152341000041104000032204000274102000168f1200003a1030000cc0000001e4a410003e6100000199b52000321e0100000d7310000a550200003b1040001db3610002d5a230000353300000c800000038320400016850300003a1010001e51000000c10000001a6304000030a210002abb520001eaa400002c9a430003d8e100000aff420000ccb200001e4a300000311050000a57120000b80000003253100000ae605000030103000081b4000014220500008b20200020aa410003d8e400001caa4100017972000007f3400000af0000000372040000ae0000000a5f1300007ce420000ac2010001cd10500001b714000192303000025101000179b4200005624000003a1000002e41000000ad7120000ee2040002ef3540003401010002ee34200007cf130001cd720000030e310000ae6020000251040000ea2040002af3020000a50000000a400000016422100000e3050001b71000002e635400011e33400008aa4000001b10300008eb300000052010001ae3610001b8b4300000b72100017871400011e33100001d1030000c8a520000913030001e121200007c5020001b1b310001b810200011e23100001b1020003652600000433210000ae6120002d93520000304010002663400000d42030001b110500016b2030000950000000942060002c320400000d1020001ec2310001e33600000a4b200002802100002aba420002413400000b8a130000462210001ca10000003040300000f10300016571300012561200008d0000002751020001edb4000000b10500016936000004f20200038e6100001e0350000274a010000bf2030000c1a430000d630400007cf430001b7b500002c53420002252120001cd35000003b610000139221000168f10000274b5100008000000001d632000030e300002d5a0300007c000000263101000191b430002b161200039b1000002c9b210001443040000aea430000ada320000fe10000008da4000014fa41000081a0300000f5020001b92120001de3410002d71020002076150001c023100018ab1300038e1000002b831400031920200000f40300021b1030002d010300018a1020000ad6120002b03520000a473100008da5300001d6350000063320000493210000690000001392040002c91030000193400000ada3100031a20400007ca300002a83540001ef303000095a430000c875000007cf400003e5303000274100000168401000178b4300008ea130001ee721000058000000380350000030e4000000fe3000001d1010001781020000fea40000377100000274a4100015222100021e260000030f320000882030000dd3240001e571300001da1400004c000000125a410001516120002302240001fe7510002963140002302210001af3420002de2040000af74000012610000014220600029332400020771500013d304000299314000081a230003a9340000080a23000041a420000305000002bdb5000020ab5100036110000035f1000003ec7200002aab500001b1b500001ee1030003a43400002c0b500002c910200028e3420000403310002ab102000189360000166b3200021d2130001ea10300003173000007234200020761000010cb51000041000000229a020001486100001f86140001651050000aff3100029e30500039ba010002297320003e836000006e3410002f5b50000031b2100000fe40000030a310000903600002813530000c033400003a00000021b1010001b63500003d8710000030f420000d52400001cdb420001e4b4100027d33200020ab310001caa4000000ff4100028b100000229b320000a5f42000162a4000027833100015510500001d715000187360000151b43000217a4000034410000003100000003000000015110100021fb520003ed330000148b320001c1b510001cd102000081b2100000f500000207a020003662040003371000001f8101000306a010000b62050000a5e0400026d3510000e310000026c3230001d020300032834000004ca320002ab10300021421200026a3410001c1101000207b520002663530000c8a0200002500000009f324000041a510002963040001b81040001f8a0200000b72000014f61200010630400001d0000001b11030003211000001e4b510001b010300006236200001b0000001e46100001feb52000257313000256334000129105000126a420001f8b52000126b50000011712000015000000251343000229a5200021d71300007cf1200001100000000f00000027410100002e2210001eda2100012610500011fb4200009b331000166a5000001171300000d00000034010000003ba1300011b6030000a550000000b00000021fa420001f86100004103400000c322100011e212000199b310002343600000af50200001d6300000feb5000009234100011b1050001651010001edb510001cd100000135a030001d82300001ce215000168e20000110b32000015620000031a240003061000000ae603000199101000025a5100039a2030000f7b4000029d3100000a5503000207a4200011010100023530400010c1050002d2330
  | 7 => 0x8503000004a5400001f10400002bb6000001cb2300000eb3200003560400000e10600000110000001910400001a60400000db42000021101000003a4300001e102000002a4200001db2000000d10600001571300001c60300001d103000018104000008f30000000606000003613000001a4200002fa04000013a60000003a41000000a5100001bb63000031e40000025f02000002a50000003b10000018b41000008f5200001140100001ef45000017b21000008e5200000cb13000015105000010402000017b6000000c10600001ca63000011405000033b03000036a60000005100000002604000011f3100001040500002550000000650100000c70400002c60300001d105000020e50000029340000036730000010f42000006f5000000eb60000014104000013105000019a40000027f04000031e5000000962100001ba5300000ba21000012a2000001c74100000bb53000014b41000007100000006f12000011f1000000b10600002f604000019b63000025f30000031500000024100000006f53000011e31000012103000001a3000002ae2000001c341000006e53000018b01000011e2000000b604000017b61000004705000010e42000025e50000008f2000001a723000016b6400000a106000009a61000023100000000706000009b53000011102000036b2000000910200001d610000009606000015b14000010103000020f2000001f604000008b2000001a323000008105000019a13000025e3000000ea20000001330000016b0300001c103000001b21000014b61000009705000003612000013b64000008f32000007b41000014a41000036b40000010f40000007102000030620000016a5400002820300000e103000005b60000020f4000001f60600000b60600002ae3000000fb30000024e0200001974200000d10400000ca50000006f32000012a51000005a5000001b103000015a2400000eb31000019612000018743000012b6200001c105000017723000018605000016100000004a21000023e01000019342000012b51000027713000016713000006b3200000f10000001461000001c704000013a2400000610500000b221000019712000003a51000018343000011b5100002860400001732300001575300000060100001a606000010b52000006f1300001870400001631300002f70300001b104000020e3000000b603000005b2000001a104000025e40000008f31000013a04000012a4100000eb2000001474300001535300002bb40000012a5200001375300001c60400001ef4000001da3000000fb63000010e41000019103000013705000016b2100000c100000007340000006e5000000b105000011e5000000b70300001710000000eb61000017b0300000ea31000014343000011a4100001335300000210000000db63000012b2000000774000001610400000fb60000019213000013723000030e10000012731000005b43000031f4000002f603000008e3100000510200000a103000015104000036b30000019105000012a30000004b1300000fa5300000910500000640500000410600000361000001233100000772100002510000000cb6400002130400002bb21000018105000005b40000013703000003b12000017104000006f30000026100000010731000028100000002b3100000ea51000008102000013104000003106000002603000030f5000000210600000136000001610200000da0300000cb03000001b3100001ee1000002ab10000000b4300000110600000f721000007104000015106000010331000020f30000003b50000000106000019b50000001730000011e4000001db4000000bb6400000e732000012102000027e02000003a20000031f0200001140300000ca2400000640000000d74200001410500000f321000021725000013101000031503000010404000030504000008e40000011e5300000e332000020a3000002ae50000011101000003220000036a30000010e5400000ab6200000d342000028606000006103000010102000024e40000003a50000013713000030f10000032b41000032203000008f40000009b2400000c713000012104000030f41000014b50000010f1000000ba24000020e4000000c703000011f45000008b5100000f103000033100000015704000031f51000023e30000026b30000031e5100001d71000001d71400001971600001670300000c60300001d61400000c31300002170300001c60500000e10100001110300001150500000c303000007b23000008e3000003510000000d103000010104000024e5000001a70400001ee3000000aa5200001050500000b753000016303000006e42000009a64000033b60000012a60000016604000032a4000000f104000024500000023e40000015721000008a4100000610000000b353000006f4200000510400001263000000c10400000e10400000260600000a730000026740000003b5100000d10500002350000001c606000007a63000013726000009753000015705000011620000006a40000003101000013704000031400000002103000025f50000016721000008720000030f31000006e1200001f100000009353000016a6000000110300000b10400002af1000001fa0400000c10500000010400000176000000b605000004603000007741000006e30000008320000002706000030b31000003b60000012a5000001371500002fb1300000420400000734100001770300000a10200000060500002f10600002a503000005721000008403000020a40000010e4000000910400000b10100000362000000e610000003b40000035a5000001ef50000005b2100001a603000009706000008e53000006732000017303000008101000004b64000012b6100002af31000000100000027e05000010f5100001a100000007a40000019b20000003b63000002b62000003710000009100000003b6100000a104000006332000007103000031f50000003a61000020e2000002b703000008f4500000910100002eb32000036610000001b62000011402000001a32000017b4000002e106000000b61000010f30000011f21000019730000005a61000000704000031f3000001040300000810300002db4200001f603000010f32000006f1000002750000000850500002cb4300001da40000004a2400002c10600002f100000030e20000006e51000028603000003a5300000710500002bb50000027504000002a5200001d630000005743000024f4000002c604000025e02000001a5200001db3000001ee40000004713000000a21000027f4200000ea60000006f02000006f4500000cb60000005343000023f3000001150400001872400002bb4300000371200000273100002974000002b10600001040000001223000001db50000004313000027f13000006101000011f51000017760000027e1300001e720000011e21000006505000025504000026b50000001731000033b21000033b50000010f52000000705000018604000028605000000743000003312000011e32000010e32000002331000015715000029b50000004a0400002a105000010e43000006f40000011e45000026b21000001331000024f02000005101000025f42000003b4100001da50000000343000015102000024503000004104000030f30000019a50000025f53000011e41000011e43000025e53000007330000023f0100000310300001410200001072000000eb30000002102000013102000014703000025b50000023502000032a03000024f31000029b41000009603000029106000007730000008f5000001310000000110200000510500001da60000027f3200000470600000460500000010100001aa50000032b62000014100000011400000032a62000021704000004105000031a02000028b41000027f05000024b3100000270400002810600002a402000010501000003b3000000eb50000009a04000026b60000027b32000003104000019b4000000210400002a405000031b5100000310000001d313000020503000009204000031a51000010e10000001b60000008f2100002af32000005b50000035203000010101000007b21000001104000028a0300002c606000014b40000027f43000036b50000026b4100000010500000ca60000025f32000026106000000603000013b60000020f3100002c100000005a6000000f101000006f52000031e30000026b4000000f105000025b3200000e710000009704000020f5200000ea4000001e40000000e102000020e52000025105000027e0400002ae3200000d10200000e10500002440000001c10000003330400003260300000850400000c604000025f4300000640300001aa41000004100000015703000035102000020f50000034605000008f51000029b60000023400000008e21000027f03000024105000027605000017721000027401000036710000008e3200000c10300001ef5300001ee53000018b5100000c10200002fa50000036a2000002f71300002af40000008e4500001ee5000002310400002ae1000002710000002f313000020f21000008e4100001933000002b100000008e43000000703000022b4200000650400000b10300002910400001570600002210600001c32300002540500000b10200002a610000014b51000018a51000021b53000006b50000017a41000020b21000024f50000029b3000002ae4000000eb4000001d615000011f40000020105000028104000006e13000013604000000604000020e10000011f30000024402000008500000003a3000002710300001f605000035a60000024f30000020f3200001ef31000006e4500002170500000a105000023f4000002440500000910300001261000001fb53000019a20000024f3200001db6100001ef10000009106000017360000019610000023401000008100000026104000023f2000001eb31000014a51000006500000008104000006e4100002340400001e10500001db42000036a40000001b40000023f2100001d10100000460400000ba0400000b621000034606000030e30000007101000016b5000002f10200000ea50000020b5000001ef30000007106000008e2000002510300001c706000010e50000006e40000027e52000011e30000024e32000006502000008501000028a21000003a4000002fa60000030f2000003460300002f204000000602000020405000027f5200000eb41000007a60000020f10000023e21000006102000035a0300000b20400000ba06000011f20000006104000010e20000030f40000032a50000025e12000008e4200001e40200000fb50000026b6300000172100002af50000006e32000015b0400001e40500001f20400001c625000029b4000002c102000007b60000025f1200003410000000ea41000030e40000025f40000022104000006404000024e41000032a6000002910000002af30000021b0400000b206000008f43000036b60000018603000021105000005703000020102000017b50000011f5000000cb50000024a02000013603000024f41000025e42000033b04000032100000005103000024a4100001cb41000012b5000000510600001c102000006e4300000fa4000002862100002b102000024b52000004103000012b40000030e5000001ef20000001b1000002760400001f105000004102000023a01000024b41000031100000003102000033703000008f53000002101000003a10000024e31000003105000023b4100001e103000027f0200001bb0200000210500000020100001d10400001ab2300001b106000009a21000001101000010f5000001a106000020e41000000103000001b30000033303000006f41000001a40000001105000024e3000000b100000000102000024a31000024a42000007000000022b6300001d230000007b30000020f41000019a6000000ea30000010f20000014b60000011503000021b24000023e20000026340000036a50000012a40000006402000023a3100000462500001050400001ee4100002ca50000015616000006f51000003a6000001ee20000031e02000019b42000001a60000020e31000012b41000019106000006000000005a40000019a3000001fb1400003633000003372100001ef41000022a53000012b30000010f41000018b43000017b23000006e02000018102000012710000000621000011f52000007a50000017106000009604000011e5200001eb52000015b21000015100000016b13000035603000021a64000019710000006e52000010f5300001db13000016106000010e53000011b20000016b60000007b50000015b53000015101000026102000022742000007b4000001fa24000021753000014b43000020721000013b53000010e30000011e1000001410600001310600002234200001ea4200002672100001da20000012b6000001c10400001da6300003370400000500000000470300002135300002032100000970300001f753000004000000021b6000002af20000012b31000027e03000018606000012106000010f3100001e73100000300000001db6000000200000000371300001d74200002040300002110000001f353000019b60000015304000016704000001a50000034604000001000000001b50000011105000003b20000004621000020e53000010b3100000000000001e33100000460600001010500000960500001d34200000fb40000018100000011f32000019b30000005a51000002703000010f4300000fb2100001872300002b72100000f106
  | 8 => 0x503000000f30000000f52000000e52000000f20000000b20000000105000000f32000000401000000405000000f31000000e31000000102000000e40000000f40000000b51000000e30000000a41000000720000000320000000403000000e53000000101000000f45000000103000000505000000f50000000402000000f21000000504000000f51000000e21000000e32000000e45000000e41000000e43000000500000000100000000104000000e20000000501000000404000000e42000000f43000000400000000f53000000000000000e50000000a31000000e51000000f42000000502000000f10000000e10000000f41
  | _ => 0
def Z_I (s : ℕ) := bar 241 (Sgen 241 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 51 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 51 0 = true := h_4_0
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
theorem h_5_900 : span (Z_I 5) 4 900 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 904 0 = true := (@span_join (Z_I 5) 900 0 4 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900)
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
theorem h_6_1800 : span (Z_I 6) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1950 : span (Z_I 6) 122 1950 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2072 0 = true := (@span_join (Z_I 6) 1950 0 122 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950)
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
theorem h_7_900 : span (Z_I 7) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1050 : span (Z_I 7) 40 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1090 0 = true := (@span_join (Z_I 7) 1050 0 40 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 55 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 55 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376099376943595525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 241 9 (fun x : Fin 6 → Bool => (18376099376943595525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (1 : ℕ).testBit i.val), (fun i : Fin 6 => (0 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376099376943595525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [13, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [14, 12]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376099376943595525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_129582__k10

theorem PEqualNP.Outside.V_meta_129582__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376099376943595525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376099376943595525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_129582__k10.upper, PEqualNP.Outside.V_meta_129582__k10.lower⟩
