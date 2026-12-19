import Direct300.Schedule

namespace Direct300.S7321

def slice : Slice := ⟨25358419308, 25361726986, 85232527934, 85244171882, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206730 := by decide +kernel

def plan : Schedule 25358419308 25361726986 85232527934 85244171882 :=
  .leaf slice bounds.1

end Direct300.S7321
