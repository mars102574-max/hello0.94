import Direct300.Schedule

namespace Direct300.S9079

def slice : Slice := ⟨31145522454, 31148799677, 105702590988, 105714234936, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204827 := by decide +kernel

def plan : Schedule 31145522454 31148799677 105702590988 105714234936 :=
  .leaf slice bounds.1

end Direct300.S9079
