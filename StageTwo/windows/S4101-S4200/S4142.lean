import Direct300.Schedule

namespace Direct300.S4142

def slice : Slice := ⟨14724314289, 14727705609, 48216170028, 48227815036, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211958 := by decide +kernel

def plan : Schedule 14724314289 14727705609 48216170028 48227815036 :=
  .leaf slice bounds.1

end Direct300.S4142
