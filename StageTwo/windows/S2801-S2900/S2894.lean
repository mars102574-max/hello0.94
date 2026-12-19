import Direct300.Schedule

namespace Direct300.S2894

def slice : Slice := ⟨10460054085, 10463500011, 33683198260, 33694843269, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215371 := by decide +kernel

def plan : Schedule 10460054085 10463500011 33683198260 33694843269 :=
  .leaf slice bounds.1

end Direct300.S2894
