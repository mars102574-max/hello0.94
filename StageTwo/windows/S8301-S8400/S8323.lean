import Direct300.Schedule

namespace Direct300.S8323

def slice : Slice := ⟨28663382932, 28666672392, 96899765239, 96911409189, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205592 := by decide +kernel

def plan : Schedule 28663382932 28666672392 96899765239 96911409189 :=
  .leaf slice bounds.1

end Direct300.S8323
