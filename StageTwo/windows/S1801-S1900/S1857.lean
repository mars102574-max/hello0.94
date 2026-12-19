import Direct300.Schedule

namespace Direct300.S1857

def slice : Slice := ⟨6853210067, 6856725996, 21607323483, 21618968493, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219746 := by decide +kernel

def plan : Schedule 6853210067 6856725996 21607323483 21618968493 :=
  .leaf slice bounds.1

end Direct300.S1857
