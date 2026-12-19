import Direct300.Schedule

namespace Direct300.S8547

def slice : Slice := ⟨29399802056, 29403087768, 99508009906, 99519653854, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205357 := by decide +kernel

def plan : Schedule 29399802056 29403087768 99508009906 99519653854 :=
  .leaf slice bounds.1

end Direct300.S8547
