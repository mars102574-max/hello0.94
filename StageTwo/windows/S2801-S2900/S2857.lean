import Direct300.Schedule

namespace Direct300.S2857

def slice : Slice := ⟨10332517063, 10335964981, 33252332912, 33263977922, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215495 := by decide +kernel

def plan : Schedule 10332517063 10335964981 33252332912 33263977922 :=
  .leaf slice bounds.1

end Direct300.S2857
