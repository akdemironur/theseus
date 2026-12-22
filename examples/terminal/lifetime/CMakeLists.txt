cmake_minimum_required(VERSION 3.20)
project(Release LANGUAGES CXX)
add_library(release STATIC release.cpp)
target_compile_features(release PRIVATE cxx_std_20)
