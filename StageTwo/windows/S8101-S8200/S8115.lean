import Direct300.Schedule

namespace Direct300.S8115

def slice : Slice := ⟨27978803025, 27982096063, 94477823763, 94489467710, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205815 := by decide +kernel

def plan : Schedule 27978803025 27982096063 94477823763 94489467710 :=
  .leaf slice bounds.1

end Direct300.S8115
