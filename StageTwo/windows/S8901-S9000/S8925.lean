import Direct300.Schedule

namespace Direct300.S8925

def slice : Slice := ⟨30640644627, 30643924251, 103909422780, 103921066730, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204977 := by decide +kernel

def plan : Schedule 30640644627 30643924251 103909422780 103921066730 :=
  .leaf slice bounds.1

end Direct300.S8925
