import Direct300.Schedule

namespace Direct300.S7554

def slice : Slice := ⟨26128587080, 26131890291, 87945568144, 87957212097, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206451 := by decide +kernel

def plan : Schedule 26128587080 26131890291 87945568144 87957212097 :=
  .leaf slice bounds.1

end Direct300.S7554
