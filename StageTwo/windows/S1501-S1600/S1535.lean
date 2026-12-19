import Direct300.Schedule

namespace Direct300.S1535

def slice : Slice := ⟨5716261381, 5719808218, 17857630448, 17869275457, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221678 := by decide +kernel

def plan : Schedule 5716261381 5719808218 17857630448 17869275457 :=
  .leaf slice bounds.1

end Direct300.S1535
