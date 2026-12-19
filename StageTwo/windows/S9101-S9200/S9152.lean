import Direct300.Schedule

namespace Direct300.S9152

def slice : Slice := ⟨31384719254, 31387995354, 106552599295, 106564243243, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204757 := by decide +kernel

def plan : Schedule 31384719254 31387995354 106552599295 106564243243 :=
  .leaf slice bounds.1

end Direct300.S9152
