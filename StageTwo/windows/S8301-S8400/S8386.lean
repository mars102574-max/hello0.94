import Direct300.Schedule

namespace Direct300.S8386

def slice : Slice := ⟨28870585834, 28873874229, 97633334049, 97644977999, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205525 := by decide +kernel

def plan : Schedule 28870585834 28873874229 97633334049 97644977999 :=
  .leaf slice bounds.1

end Direct300.S8386
