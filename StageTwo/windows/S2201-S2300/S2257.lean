import Direct300.Schedule

namespace Direct300.S2257

def slice : Slice := ⟨8253153109, 8256637919, 26265327254, 26276972263, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217801 := by decide +kernel

def plan : Schedule 8253153109 8256637919 26265327254 26276972263 :=
  .leaf slice bounds.1

end Direct300.S2257
