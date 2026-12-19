import Direct300.Schedule

namespace Direct300.S6192

def slice : Slice := ⟨21610853351, 21614185115, 72086509056, 72098153002, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208236 := by decide +kernel

def plan : Schedule 21610853351 21614185115 72086509056 72098153002 :=
  .leaf slice bounds.1

end Direct300.S6192
