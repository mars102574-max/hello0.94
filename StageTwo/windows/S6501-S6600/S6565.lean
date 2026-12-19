import Direct300.Schedule

namespace Direct300.S6565

def slice : Slice := ⟨22852013018, 22855336331, 76429702184, 76441346131, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207708 := by decide +kernel

def plan : Schedule 22852013018 22855336331 76429702184 76441346131 :=
  .leaf slice bounds.1

end Direct300.S6565
