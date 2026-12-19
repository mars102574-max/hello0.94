import Direct300.Schedule

namespace Direct300.S6193

def slice : Slice := ⟨21614185115, 21617516857, 72098153002, 72109796955, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208234 := by decide +kernel

def plan : Schedule 21614185115 21617516857 72098153002 72109796955 :=
  .leaf slice bounds.1

end Direct300.S6193
