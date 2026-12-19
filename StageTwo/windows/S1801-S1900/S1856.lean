import Direct300.Schedule

namespace Direct300.S1856

def slice : Slice := ⟨6849694052, 6853210067, 21595678475, 21607323483, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219751 := by decide +kernel

def plan : Schedule 6849694052 6853210067 21595678475 21607323483 :=
  .leaf slice bounds.1

end Direct300.S1856
