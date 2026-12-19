import Direct300.Schedule

namespace Direct300.S5777

def slice : Slice := ⟨20226101180, 20229443022, 67254270051, 67265914001, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208866 := by decide +kernel

def plan : Schedule 20226101180 20229443022 67254270051 67265914001 :=
  .leaf slice bounds.1

end Direct300.S5777
