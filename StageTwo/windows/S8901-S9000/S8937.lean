import Direct300.Schedule

namespace Direct300.S8937

def slice : Slice := ⟨30679999074, 30683278509, 104049150171, 104060794122, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204965 := by decide +kernel

def plan : Schedule 30679999074 30683278509 104049150171 104060794122 :=
  .leaf slice bounds.1

end Direct300.S8937
