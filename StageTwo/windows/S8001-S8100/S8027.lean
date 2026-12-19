import Direct300.Schedule

namespace Direct300.S8027

def slice : Slice := ⟨27688947046, 27692241629, 93453156213, 93464800164, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205912 := by decide +kernel

def plan : Schedule 27688947046 27692241629 93453156213 93464800164 :=
  .leaf slice bounds.1

end Direct300.S8027
