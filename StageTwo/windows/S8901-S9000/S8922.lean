import Direct300.Schedule

namespace Direct300.S8922

def slice : Slice := ⟨30630805661, 30634085332, 103874490931, 103886134880, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204980 := by decide +kernel

def plan : Schedule 30630805661 30634085332 103874490931 103886134880 :=
  .leaf slice bounds.1

end Direct300.S8922
