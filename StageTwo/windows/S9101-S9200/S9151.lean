import Direct300.Schedule

namespace Direct300.S9151

def slice : Slice := ⟨31381443139, 31384719254, 106540955347, 106552599295, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204758 := by decide +kernel

def plan : Schedule 31381443139 31384719254 106540955347 106552599295 :=
  .leaf slice bounds.1

end Direct300.S9151
