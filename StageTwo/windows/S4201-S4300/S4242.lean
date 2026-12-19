import Direct300.Schedule

namespace Direct300.S4242

def slice : Slice := ⟨15063268684, 15066656432, 49380670969, 49392315981, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211735 := by decide +kernel

def plan : Schedule 15063268684 15066656432 49380670969 49392315981 :=
  .leaf slice bounds.1

end Direct300.S4242
