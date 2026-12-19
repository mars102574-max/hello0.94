import Direct300.Schedule

namespace Direct300.S4141

def slice : Slice := ⟨14720922932, 14724314289, 48204525017, 48216170028, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211960 := by decide +kernel

def plan : Schedule 14720922932 14724314289 48204525017 48216170028 :=
  .leaf slice bounds.1

end Direct300.S4141
