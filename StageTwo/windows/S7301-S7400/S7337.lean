import Direct300.Schedule

namespace Direct300.S7337

def slice : Slice := ⟨25411339818, 25414647185, 85418831123, 85430475074, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206711 := by decide +kernel

def plan : Schedule 25411339818 25414647185 85418831123 85430475074 :=
  .leaf slice bounds.1

end Direct300.S7337
