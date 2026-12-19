import Direct300.Schedule

namespace Direct300.S1349

def slice : Slice := ⟨5054607381, 5058175488, 15691658693, 15703303703, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223007 := by decide +kernel

def plan : Schedule 5054607381 5058175488 15691658693 15703303703 :=
  .leaf slice bounds.1

end Direct300.S1349
