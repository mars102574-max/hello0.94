import Direct300.Schedule

namespace Direct300.S5762

def slice : Slice := ⟨20175970522, 20179312742, 67079610812, 67091254758, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208889 := by decide +kernel

def plan : Schedule 20175970522 20179312742 67079610812 67091254758 :=
  .leaf slice bounds.1

end Direct300.S5762
