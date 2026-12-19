import Direct300.Schedule

namespace Direct300.S9267

def slice : Slice := ⟨31761370862, 31764645213, 107891653479, 107903297427, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204647 := by decide +kernel

def plan : Schedule 31761370862 31764645213 107891653479 107903297427 :=
  .leaf slice bounds.1

end Direct300.S9267
