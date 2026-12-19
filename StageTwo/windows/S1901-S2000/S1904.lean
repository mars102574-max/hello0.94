import Direct300.Schedule

namespace Direct300.S1904

def slice : Slice := ⟨7018365887, 7021877798, 22154638928, 22166283937, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219495 := by decide +kernel

def plan : Schedule 7018365887 7021877798 22154638928 22166283937 :=
  .leaf slice bounds.1

end Direct300.S1904
