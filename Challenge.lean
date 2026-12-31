/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter Asymptotics

/-!
Vendored verbatim definitions from `google-deepmind/formal-conjectures`
(Apache-2.0, The Formal Conjectures Authors):
- `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`
- `FormalConjectures/ErdosProblems/902.lean`
-/

namespace Digraph

variable {V : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace Erdos902

/-- `HasPropertyS G n` is Schütte's property $S_n$ [Er63c]: every set `E` of `n` vertices is
dominated by a vertex outside it, that is, some vertex `x ∉ E` has an edge to every vertex of
`E`. -/
def HasPropertyS {V : Type*} (G : Digraph V) (n : ℕ) : Prop :=
  ∀ E : Finset V, E.card = n → ∃ x ∉ E, ∀ e ∈ E, G.Adj x e

/-- $f(n)$: the least number of vertices of a tournament with property $S_n$.

A tournament with fewer than $n$ vertices has no set of $n$ vertices, so it has property $S_n$
vacuously; the condition `n ≤ m` excludes this case. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}

/--
Szekeres and Szekeres [SzSz65] proved that $f(3)=19$ and
$$n2^n \ll f(n).$$

This is the statement for $f(3)$.
-/
theorem erdos_902.variants.szekeres_f_three : f 3 = 19 := by
  sorry

/--
Szekeres and Szekeres [SzSz65] proved that $f(3)=19$ and
$$n2^n \ll f(n).$$

This is the lower bound.
-/
theorem erdos_902.variants.szekeres_lower :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * n * 2 ^ n ≤ (f n : ℝ) := by
  sorry

/--
Erdős [Er63c] proved
$$2^{n+1}-1 \leq f(n) \ll n^22^n.$$

This is the upper bound, in the form proved in [Er63c, (2)]:
$\limsup_n f(n)2^{-n}n^{-2} \leq \log 2$.
-/
theorem erdos_902.variants.erdos_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (Real.log 2 + ε) * n ^ 2 * 2 ^ n := by
  sorry

end Erdos902
