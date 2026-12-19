import Direct300.Schedule

namespace Direct300.S2450

def slice : Slice := ⟨8924461757, 8927933639, 28512814074, 28524459085, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216993 := by decide +kernel

def plan : Schedule 8924461757 8927933639 28512814074 28524459085 :=
  .leaf slice bounds.1

end Direct300.S2450
