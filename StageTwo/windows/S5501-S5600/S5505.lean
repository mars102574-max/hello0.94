import Direct300.Schedule

namespace Direct300.S5505

def slice : Slice := ⟨19316167456, 19319516339, 64087115813, 64098759764, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209306 := by decide +kernel

def plan : Schedule 19316167456 19319516339 64087115813 64098759764 :=
  .leaf slice bounds.1

end Direct300.S5505
