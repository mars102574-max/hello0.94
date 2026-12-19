import Direct300.Schedule

namespace Direct300.S8687

def slice : Slice := ⟨29859642264, 29862925687, 101138162824, 101149806770, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205214 := by decide +kernel

def plan : Schedule 29859642264 29862925687 101138162824 101149806770 :=
  .leaf slice bounds.1

end Direct300.S8687
