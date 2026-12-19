import Direct300.Schedule

namespace Direct300.S4474

def slice : Slice := ⟨15848267325, 15851646816, 52082203974, 52093847925, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211219 := by decide +kernel

def plan : Schedule 15848267325 15851646816 52082203974 52093847925 :=
  .leaf slice bounds.1

end Direct300.S4474
