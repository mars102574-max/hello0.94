import Direct300.Schedule

namespace Direct300.S4469

def slice : Slice := ⟨15831369372, 15834749030, 52023984227, 52035628180, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 211229 := by decide +kernel

def plan : Schedule 15831369372 15834749030 52023984227 52035628180 :=
  .leaf slice bounds.1

end Direct300.S4469
