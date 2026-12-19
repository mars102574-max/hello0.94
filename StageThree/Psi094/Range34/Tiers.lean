import Psi094.Range34.Book.Root
import Psi094.Range34.Banks.B2
import Psi094.Range32.Sound

namespace Psi094.Range34
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Data Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveSound
open Psi094.Range32 (stamp same_sound)

def ps0 := Psi094.Range32.Data.ps ++ g00 ++ g01 ++ g02
def beyond0 : List Nat := g03 ++ g04 ++ g05 ++ g06 ++ g07 ++ g08 ++ g09 ++ g10 ++ g11

theorem bank0_ok : bank0 = ps0.map stamp := by
  simp only [bank0,ps0,Psi094.Range32.Data.ps,
    batch0, batch1, batch2, batch3,
    List.map_append,List.append_assoc,
    same_sound Psi094.Range32.ok00,
    same_sound Psi094.Range32.ok01,
    same_sound Psi094.Range32.ok02,
    same_sound Psi094.Range32.ok03,
    same_sound Psi094.Range32.ok04,
    same_sound Psi094.Range32.ok05,
    same_sound Psi094.Range32.ok06,
    same_sound Psi094.Range32.ok07,
    same_sound Psi094.Range32.ok08,
    same_sound Psi094.Range32.ok09,
    same_sound Psi094.Range32.ok10,
    same_sound Psi094.Range32.ok11,
    same_sound Psi094.Range32.ok12,
    same_sound ok00,
    same_sound ok01,
    same_sound ok02]

theorem split0 : ps = ps0 ++ beyond0 := by
  simp only [ps,ps0,beyond0,List.append_assoc]

theorem cover0 : beyond0.all (fun p => Nat.blt 6828212688 (p*p)) = true := by decide +kernel

theorem sufficient0 {z : ℕ} (hz : z ≤ 6828212688) : OddPrimesGood z ps0 := by
  constructor
  · intro p hp
    apply primes_ok.1
    rw [split0]
    exact List.mem_append_left _ hp
  · intro p h3 ho hp hsq
    have hm := primes_ok.2 p h3 ho hp (hsq.trans (hz.trans (by decide)))
    rw [split0,List.mem_append] at hm
    rcases hm with h|h
    · exact h
    · have hx := Nat.blt_eq.mp (List.all_eq_true.mp cover0 p h)
      exact False.elim (not_lt.mpr (hsq.trans hz) hx)

#print axioms bank0_ok
#print axioms sufficient0

def ps1 := Psi094.Range32.Data.ps ++ g00 ++ g01 ++ g02 ++ g03 ++ g04 ++ g05 ++ g06
def beyond1 : List Nat := g07 ++ g08 ++ g09 ++ g10 ++ g11

theorem bank1_ok : bank1 = ps1.map stamp := by
  simp only [bank1,ps1,Psi094.Range32.Data.ps,
    batch0, batch1, batch2, batch3, batch4,
    List.map_append,List.append_assoc,
    same_sound Psi094.Range32.ok00,
    same_sound Psi094.Range32.ok01,
    same_sound Psi094.Range32.ok02,
    same_sound Psi094.Range32.ok03,
    same_sound Psi094.Range32.ok04,
    same_sound Psi094.Range32.ok05,
    same_sound Psi094.Range32.ok06,
    same_sound Psi094.Range32.ok07,
    same_sound Psi094.Range32.ok08,
    same_sound Psi094.Range32.ok09,
    same_sound Psi094.Range32.ok10,
    same_sound Psi094.Range32.ok11,
    same_sound Psi094.Range32.ok12,
    same_sound ok00,
    same_sound ok01,
    same_sound ok02,
    same_sound ok03,
    same_sound ok04,
    same_sound ok05,
    same_sound ok06]

theorem split1 : ps = ps1 ++ beyond1 := by
  simp only [ps,ps1,beyond1,List.append_assoc]

theorem cover1 : beyond1.all (fun p => Nat.blt 11293950528 (p*p)) = true := by decide +kernel

theorem sufficient1 {z : ℕ} (hz : z ≤ 11293950528) : OddPrimesGood z ps1 := by
  constructor
  · intro p hp
    apply primes_ok.1
    rw [split1]
    exact List.mem_append_left _ hp
  · intro p h3 ho hp hsq
    have hm := primes_ok.2 p h3 ho hp (hsq.trans (hz.trans (by decide)))
    rw [split1,List.mem_append] at hm
    rcases hm with h|h
    · exact h
    · have hx := Nat.blt_eq.mp (List.all_eq_true.mp cover1 p h)
      exact False.elim (not_lt.mpr (hsq.trans hz) hx)

#print axioms bank1_ok
#print axioms sufficient1

def ps2 := Psi094.Range32.Data.ps ++ g00 ++ g01 ++ g02 ++ g03 ++ g04 ++ g05 ++ g06 ++ g07 ++ g08 ++ g09 ++ g10 ++ g11
def beyond2 : List Nat := []

theorem bank2_ok : bank2 = ps2.map stamp := by
  simp only [bank2,ps2,Psi094.Range32.Data.ps,
    batch0, batch1, batch2, batch3, batch4, batch5,
    List.map_append,List.append_assoc,
    same_sound Psi094.Range32.ok00,
    same_sound Psi094.Range32.ok01,
    same_sound Psi094.Range32.ok02,
    same_sound Psi094.Range32.ok03,
    same_sound Psi094.Range32.ok04,
    same_sound Psi094.Range32.ok05,
    same_sound Psi094.Range32.ok06,
    same_sound Psi094.Range32.ok07,
    same_sound Psi094.Range32.ok08,
    same_sound Psi094.Range32.ok09,
    same_sound Psi094.Range32.ok10,
    same_sound Psi094.Range32.ok11,
    same_sound Psi094.Range32.ok12,
    same_sound ok00,
    same_sound ok01,
    same_sound ok02,
    same_sound ok03,
    same_sound ok04,
    same_sound ok05,
    same_sound ok06,
    same_sound ok07,
    same_sound ok08,
    same_sound ok09,
    same_sound ok10,
    same_sound ok11]

theorem split2 : ps = ps2 ++ beyond2 := by
  simp only [ps,ps2,beyond2,List.append_assoc,List.append_nil]

theorem cover2 : beyond2.all (fun p => Nat.blt 17179869184 (p*p)) = true := by decide +kernel

theorem sufficient2 {z : ℕ} (hz : z ≤ 17179869184) : OddPrimesGood z ps2 := by
  constructor
  · intro p hp
    apply primes_ok.1
    rw [split2]
    exact List.mem_append_left _ hp
  · intro p h3 ho hp hsq
    have hm := primes_ok.2 p h3 ho hp (hsq.trans (hz.trans (by decide)))
    rw [split2,List.mem_append] at hm
    rcases hm with h|h
    · exact h
    · have hx := Nat.blt_eq.mp (List.all_eq_true.mp cover2 p h)
      exact False.elim (not_lt.mpr (hsq.trans hz) hx)

#print axioms bank2_ok
#print axioms sufficient2
end Psi094.Range34
