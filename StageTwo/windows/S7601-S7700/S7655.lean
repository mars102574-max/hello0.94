import Direct300.Schedule

namespace Direct300.S7655

def slice : Slice := ⟨26462116557, 26465417877, 89121607034, 89133250984, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206333 := by decide +kernel

def plan : Schedule 26462116557 26465417877 89121607034 89133250984 :=
  .leaf slice bounds.1

end Direct300.S7655
