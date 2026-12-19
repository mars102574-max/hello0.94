import Direct300.Schedule

namespace Direct300.S0253

def slice : Slice := ⟨1029997536, 1033870471, 2936782618, 2948442887, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 242059 := by decide +kernel

def plan : Schedule 1029997536 1033870471 2936782618 2948442887 :=
  .leaf slice bounds.1

end Direct300.S0253
