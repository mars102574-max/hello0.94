import Direct300.Schedule

namespace Direct300.S2858

def slice : Slice := ⟨10335964981, 10339412844, 33263977922, 33275622929, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215492 := by decide +kernel

def plan : Schedule 10335964981 10339412844 33263977922 33275622929 :=
  .leaf slice bounds.1

end Direct300.S2858
