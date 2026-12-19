import Direct300.Schedule

namespace Direct300.S5877

def slice : Slice := ⟨20560161310, 20563500654, 68418664991, 68430308941, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208709 := by decide +kernel

def plan : Schedule 20560161310 20563500654 68418664991 68430308941 :=
  .leaf slice bounds.1

end Direct300.S5877
