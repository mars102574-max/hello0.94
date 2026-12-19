import Direct300.Schedule

namespace Direct300.S2859

def slice : Slice := ⟨10339412844, 10342860654, 33275622929, 33287267941, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215489 := by decide +kernel

def plan : Schedule 10339412844 10342860654 33275622929 33287267941 :=
  .leaf slice bounds.1

end Direct300.S2859
