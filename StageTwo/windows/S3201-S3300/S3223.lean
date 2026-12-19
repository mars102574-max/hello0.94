import Direct300.Schedule

namespace Direct300.S3223

def slice : Slice := ⟨11590991659, 11594421006, 37514406363, 37526051371, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214335 := by decide +kernel

def plan : Schedule 11590991659 11594421006 37514406363 37526051371 :=
  .leaf slice bounds.1

end Direct300.S3223
