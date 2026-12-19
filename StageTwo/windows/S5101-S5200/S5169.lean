import Direct300.Schedule

namespace Direct300.S5169

def slice : Slice := ⟨18189403950, 18192762071, 60174748811, 60186392762, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209883 := by decide +kernel

def plan : Schedule 18189403950 18192762071 60174748811 60186392762 :=
  .leaf slice bounds.1

end Direct300.S5169
