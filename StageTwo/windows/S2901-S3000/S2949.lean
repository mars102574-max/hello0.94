import Direct300.Schedule

namespace Direct300.S2949

def slice : Slice := ⟨10649501175, 10652944191, 34323673778, 34335318787, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215189 := by decide +kernel

def plan : Schedule 10649501175 10652944191 34323673778 34335318787 :=
  .leaf slice bounds.1

end Direct300.S2949
