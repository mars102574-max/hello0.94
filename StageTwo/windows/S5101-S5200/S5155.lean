import Direct300.Schedule

namespace Direct300.S5155

def slice : Slice := ⟨18142387271, 18145745790, 60011733522, 60023377469, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209908 := by decide +kernel

def plan : Schedule 18142387271 18145745790 60011733522 60023377469 :=
  .leaf slice bounds.1

end Direct300.S5155
