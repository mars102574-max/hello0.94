import Direct300.Schedule

namespace Direct300.S8832

def slice : Slice := ⟨30335570576, 30338851671, 102826535487, 102838179434, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205069 := by decide +kernel

def plan : Schedule 30335570576 30338851671 102826535487 102838179434 :=
  .leaf slice bounds.1

end Direct300.S8832
