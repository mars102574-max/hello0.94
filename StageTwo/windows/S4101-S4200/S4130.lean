import Direct300.Schedule

namespace Direct300.S4130

def slice : Slice := ⟨14683615617, 14687007373, 48076429914, 48088074925, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211985 := by decide +kernel

def plan : Schedule 14683615617 14687007373 48076429914 48088074925 :=
  .leaf slice bounds.1

end Direct300.S4130
