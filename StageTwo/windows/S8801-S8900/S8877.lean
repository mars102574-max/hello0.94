import Direct300.Schedule

namespace Direct300.S8877

def slice : Slice := ⟨30483204145, 30486484526, 103350513210, 103362157159, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205024 := by decide +kernel

def plan : Schedule 30483204145 30486484526 103350513210 103362157159 :=
  .leaf slice bounds.1

end Direct300.S8877
