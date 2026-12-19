import Direct300.Schedule

namespace Direct300.S4549

def slice : Slice := ⟨16101637313, 16105014330, 52955500179, 52967144130, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211064 := by decide +kernel

def plan : Schedule 16101637313 16105014330 52955500179 52967144130 :=
  .leaf slice bounds.1

end Direct300.S4549
