import Theseus.Memory

/-! Class and operation identities for a MiniVector with tracked elements. -/
namespace Theseus.Library.Mini

def planCls := "GrowthPlan"
def planTy := Ty.record planCls
def trackedCls := "Tracked"
def trackedTy := Ty.record trackedCls
def ptrTy := Ty.ptr trackedTy
def tableTy := Ty.ptr ptrTy
def cls := "MiniVector"
def ty := Ty.record cls

def allocationName := "_ZN10GrowthPlan8allocateEv"
def copyName := "_ZN10GrowthPlan4copyEv"
def trackedCtorName := "_ZN7TrackedC1EiR10GrowthPlan"
def trackedCopyName := "_ZN7TrackedC1ERKS_"
def trackedMoveName := "_ZN7TrackedC1EOS_"
def trackedAssignName := "_ZN7TrackedaSEOS_"
def trackedDtorName := "_ZN7TrackedD1Ev"
def tableCtorName := "_ZN10MiniVectorC1ER10GrowthPlani"
def appendName := "_ZN10MiniVector6appendERK7Tracked"
def growName := "_ZN10MiniVector13copy_and_growEiPK7Tracked"
def ctorName := "_ZN10MiniVectorC1ER10GrowthPlan"
def moveName := "_ZN10MiniVectorC1EOS_"
def assignName := "_ZN10MiniVectoraSEOS_"
def sizeName := "_ZNK10MiniVector4sizeEv"
def capacityName := "_ZNK10MiniVector8capacityEv"
def atName := "_ZNK10MiniVector2atEi"
def pushName := "_ZN10MiniVector9push_backERK7Tracked"
def reserveName := "_ZN10MiniVector7reserveEi"
def reserveMoveName := "_ZN10MiniVector12reserve_moveEi"
def popName := "_ZN10MiniVector8pop_backEv"
def clearName := "_ZN10MiniVector5clearEv"
def dtorName := "_ZN10MiniVectorD1Ev"

def limit : Nat := 1048576

end Theseus.Library.Mini
