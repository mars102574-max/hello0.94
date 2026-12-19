import Direct300.Schedule

namespace Direct300.S3262

def slice : Slice := ⟨11724701130, 11728128636, 37968561730, 37980206741, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214220 := by decide +kernel

def plan : Schedule 11724701130 11728128636 37968561730 37980206741 :=
  .leaf slice bounds.1

end Direct300.S3262
